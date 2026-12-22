#!/usr/bin/env python3
"""
Download a Carmel Ubuntu build from oem-share.canonical.com and turn every
board manifest into a flat, flashable build.

Usage (Linux: python3, Windows: python or py):
    python3 Canonical_build_download.py --login --email <ubuntu-one-email> --password <ubuntu-one-password>

Requirements:
    pip install requests pyyaml truststore

    truststore makes Python use the OS certificate store (Windows certificate
    store / Linux system CAs), which is needed behind corporate proxies that
    inspect HTTPS. Without it, use --ca-bundle <proxy-root-ca.pem>.

Flow:
  1. Log in to Ubuntu SSO (login.ubuntu.com) with your Ubuntu One account.
  2. List the releases under ubuntu-24.04/ and ubuntu-26.04/ and pick one
     (e.g. "x18 of 24.04", "26.04 x09", a list number or the folder name).
  3. Pick desktop or server.
  4. Check there is at least 50 GB free.
  5. Download <release>/<variant>/manifests/*.yaml and, for every manifest,
     the files it lists into <output>/<release>/<variant>/<manifest-name>/.
     dtb.bin, rawprogram0*.xml and the *.img.xz are common to all manifests
     and come from <release>/<variant>/ on the share; the per-target
     *-nhlos-bins.tar.gz comes from the URL in the manifest. The -amr and
     -ventunoq manifests are skipped (same builds as -iq9 and -iq8).
  6. Unpack *-nhlos-bins.tar.gz and *.img.xz, put rawprogram0.xml into
     partition_ufs and rawprogram0_emmc.xml into partition_emmc, then copy
     every file referenced by the rawprogram*.xml files plus the firehose
     device programmer into each partition_* folder.
  7. Print the partition_* folders to flash for each target.

Files shared by several manifests are downloaded once (into .downloads/) and
hard-linked into each manifest folder (falls back to a copy if the filesystem
does not support hard links). Interrupted downloads resume on the next run.
"""

import argparse
import getpass
import glob
import hashlib
import http.cookiejar
import lzma
import os
import re
import shutil
import sys
import tarfile
import time
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
from urllib.parse import quote, unquote, urljoin, urlparse, urlsplit, urlunsplit

import requests

try:
    import yaml
except ImportError:
    yaml = None

try:
    # Trust the OS certificate store instead of only certifi's bundle, so a
    # corporate HTTPS-inspection proxy trusted by Windows/Linux works too.
    import truststore
    truststore.inject_into_ssl()
except ImportError:
    truststore = None

SHARE_URL = "https://oem-share.canonical.com/partners/carmel/share/"
SERIES = ("ubuntu-24.04", "ubuntu-26.04")
DEFAULT_COOKIE_FILE = os.path.expanduser("~/.cache/oem-share/cookies.txt")
MIN_FREE_BYTES = 50 * 1024 ** 3
PROGRAMMERS = ("prog_firehose_ddr.elf", "prog_firehose_lite.elf", "xbl_s_devprg_ns.melf")
CHUNK = 1024 * 1024
USER_AGENT = "oem-share-download/2.0 (python-requests)"
NHLOS_SUFFIX = "-nhlos-bins.tar.gz"
# partition_* folders of each target's nhlos build that get the rootfs image
# (*.img, ~10 GB); matched against the *-nhlos-bins.tar.gz name.
IMG_PARTITIONS = (
    ("QCS6490", ("partition_ufs",)),
    ("QCS9100", ("partition_ufs",)),
    ("QCS8300", ("partition_emmc", "partition_ufs")),
    ("X1E80100", ("partition_ufs",)),  # IQ-X
    ("IQ-X", ("partition_ufs",)),
)
DEFAULT_IMG_PARTITIONS = ("partition_ufs",)
# Targets whose partition_emmc gets Canonical's rawprogram0_emmc.xml; for all
# other targets it is skipped and partition_emmc is left as shipped.
EMMC_TARGETS = ("QCS8300",)
# Manifests (by board suffix) that are not built because another manifest
# produces the same build.
SKIP_MANIFESTS = (
    ("amr", "same build as iq9"),
    ("ventunoq", "same build as iq8 (QCS8300)"),
)
# Final "what to flash" summary: (keys matched in the nhlos name, label,
# partition_* folders to flash).
FLASH_GROUPS = (
    (("QCS6490",), "QCS6490", ("partition_ufs",)),
    (("QCS9100",), "QCS9100/AMR", ("partition_ufs", "partition_spinor")),
    (("QCS8300",), "QCS8300(Monaco)", ("partition_ufs", "partition_spinor")),
    (("QCS8300",), "QCS8300(Monza)", ("partition_emmc", "partition_spinor")),
    (("X1E80100", "IQ-X"), "IQX(Hamoa/Purwa)", ("partition_ufs", "partition_spinor")),
)
SYSTEM_CA_BUNDLES = ("/etc/ssl/certs/ca-certificates.crt",  # Debian/Ubuntu
                     "/etc/pki/tls/certs/ca-bundle.crt")    # Fedora/RHEL
WINDOWS_PATH_HEADROOM = 200  # longest path below the work dir, roughly

ACCOUNT_HELP = """
Could not log in to / access the Carmel OEM share. Please check:
  1) You have an Ubuntu One account - create one at <https://login.ubuntu.com/>
  2) Your account is added to the Carmel project - send a mail to
     "luca.corna@canonical.com" asking to be added to the carmel project.
"""

SSL_HELP = """
The HTTPS certificate of the server could not be verified.
"self-signed certificate in certificate chain" means your network (corporate
proxy / firewall) inspects HTTPS with its own root certificate, which Python
does not trust by default. Fix it with one of:
{first}
  - Pass the proxy's root CA explicitly:  --ca-bundle <root-ca.pem>
    (or set the REQUESTS_CA_BUNDLE environment variable).
    Windows: run certmgr.msc -> Trusted Root Certification Authorities ->
    Certificates -> your company/proxy CA -> All Tasks -> Export ->
    "Base-64 encoded X.509 (.CER)".
    Linux: the CA is usually in /usr/local/share/ca-certificates/ or ask IT.
"""


class LoginError(Exception):
    pass


# ---------------------------------------------------------------------------
# HTML parsing helpers (stdlib only)
# ---------------------------------------------------------------------------

class FormParser(HTMLParser):
    """Collect <form>s with their fields, submit buttons and error texts."""

    def __init__(self):
        super().__init__()
        self.forms = []
        self.errors = []
        self._error_depth = 0

    def handle_starttag(self, tag, attrs):
        a = {k: (v or "") for k, v in attrs}
        cls = a.get("class", "")
        if self._error_depth or re.search(r"\b(error|errors|errorlist|p-notification--negative)\b", cls):
            self._error_depth += 1
        if tag == "form":
            self.forms.append({"action": a.get("action", ""), "method": a.get("method", "get").lower(),
                               "fields": {}, "buttons": []})
            return
        if not self.forms or tag not in ("input", "button", "select", "textarea"):
            return
        form = self.forms[-1]
        name = a.get("name")
        if not name:
            return
        typ = a.get("type", "submit" if tag == "button" else "text").lower()
        if typ in ("submit", "image"):
            form["buttons"].append((name, a.get("value", "")))
        elif typ in ("checkbox", "radio"):
            if "checked" in a:
                form["fields"][name] = a.get("value", "on")
        else:
            form["fields"][name] = a.get("value", "")

    def handle_endtag(self, tag):
        if self._error_depth:
            self._error_depth -= 1

    def handle_data(self, data):
        if self._error_depth and data.strip():
            self.errors.append(data.strip())


class LinkParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            href = dict(attrs).get("href")
            if href:
                self.links.append(href)


def parse_forms(html):
    p = FormParser()
    p.feed(html)
    return p.forms, p.errors


# ---------------------------------------------------------------------------
# Session / login
# ---------------------------------------------------------------------------

class OemShare:
    def __init__(self, base_url, cookie_file, email=None, password=None, ca_bundle=None):
        self.base_url = base_url if base_url.endswith("/") else base_url + "/"
        self.host = urlparse(self.base_url).netloc
        self.email = email
        self.password = password
        self.cookie_file = cookie_file
        self.s = requests.Session()
        self.s.headers["User-Agent"] = USER_AGENT
        if ca_bundle:
            self.s.verify = ca_bundle
        elif not truststore and not (os.environ.get("REQUESTS_CA_BUNDLE") or os.environ.get("CURL_CA_BUNDLE")):
            # No truststore: on Linux at least use the system CA bundle.
            self.s.verify = next((p for p in SYSTEM_CA_BUNDLES if os.path.isfile(p)), True)
        self.s.cookies = http.cookiejar.LWPCookieJar(cookie_file)
        if os.path.exists(cookie_file):
            try:
                self.s.cookies.load(ignore_discard=True, ignore_expires=True)
            except (http.cookiejar.LoadError, OSError):
                pass

    def save_cookies(self):
        os.makedirs(os.path.dirname(self.cookie_file), exist_ok=True)
        self.s.cookies.save(ignore_discard=True, ignore_expires=True)
        os.chmod(self.cookie_file, 0o600)

    def _is_login_redirect(self, resp):
        if resp.is_redirect and "/login" in resp.headers.get("Location", ""):
            return True
        return urlparse(resp.url).path.startswith("/login")

    def get(self, url, **kw):
        """GET a URL; on the share, log in transparently if the session expired."""
        if urlparse(url).netloc != self.host:
            resp = self.s.get(url, **kw)
            resp.raise_for_status()
            return resp
        resp = self.s.get(url, allow_redirects=False, **kw)
        if self._is_login_redirect(resp):
            self.login()
            resp = self.s.get(url, allow_redirects=False, **kw)
            if self._is_login_redirect(resp):
                raise LoginError("Still redirected to login after logging in.")
        # Follow any remaining (non-login) redirects, e.g. to a storage backend.
        if resp.is_redirect:
            resp = self.s.get(urljoin(url, resp.headers["Location"]), **kw)
        if resp.status_code in (401, 403):
            raise LoginError(f"Access denied ({resp.status_code}) for {url}. "
                             "Your account may not be in the carmel project.")
        resp.raise_for_status()
        return resp

    def _submit(self, resp, form, extra=None, button=None):
        data = dict(form["fields"])
        if button:
            data[button[0]] = button[1]
        if extra:
            data.update(extra)
        url = urljoin(resp.url, form["action"] or resp.url)
        headers = {"Referer": resp.url}  # Django CSRF check on login.ubuntu.com needs this
        if form["method"] == "post":
            return self.s.post(url, data=data, headers=headers)
        return self.s.get(url, params=data, headers=headers)

    def login(self):
        print("Logging in to Ubuntu SSO (login.ubuntu.com)...")
        email = self.email or os.environ.get("OEM_SHARE_EMAIL") or input("Ubuntu One email: ").strip()
        password = (self.password or os.environ.get("OEM_SHARE_PASSWORD")
                    or getpass.getpass("Ubuntu One password: "))
        self.email, self.password = email, password

        # Hitting the share unauthenticated returns an auto-submitting OpenID form.
        resp = self.s.get(self.base_url)
        sent_password = sent_otp = False
        errors = []
        for _ in range(15):
            on_share = urlparse(resp.url).netloc == self.host
            forms, errors = parse_forms(resp.text)

            if on_share and not urlparse(resp.url).path.startswith(("/login", "/openid")):
                if resp.status_code in (401, 403):
                    raise LoginError("Logged in, but access to the share was denied "
                                     "(account not in the carmel project?).")
                self.save_cookies()
                print("Login successful.\n")
                return

            login_form = next((f for f in forms if "password" in f["fields"] and "email" in f["fields"]
                               and "+new_account" not in f["action"]), None)
            otp_form = next((f for f in forms if "oath_token" in f["fields"]), None)

            if login_form:
                if sent_password:
                    raise LoginError("Login failed: " + (" ".join(errors) or "invalid email or password"))
                sent_password = True
                resp = self._submit(resp, login_form,
                                    {"email": email, "password": password, "user-intentions": "login"},
                                    button=("continue", ""))
            elif otp_form:
                if sent_otp:
                    raise LoginError("2FA failed: " + (" ".join(errors) or "invalid code"))
                sent_otp = True
                code = input("2FA one-time code: ").strip()
                resp = self._submit(resp, otp_form, {"oath_token": code}, button=("continue", ""))
            elif forms:
                # Either the OpenID auto-submit form or the SSO "+decide" page
                # asking to share email/team membership with oem-share: accept.
                form = next((f for f in forms if "+decide" in f["action"]), forms[0])
                ok = next((b for b in form["buttons"] if not re.search(r"cancel|no|deny", b[0], re.I)), None)
                resp = self._submit(resp, form, button=ok)
            else:
                break
        raise LoginError(f"Unexpected page during login: {resp.url} (HTTP {resp.status_code})"
                         + (": " + " ".join(errors) if errors else ""))

    def logout(self):
        self.s.cookies.clear()
        if os.path.exists(self.cookie_file):
            os.remove(self.cookie_file)

    # -----------------------------------------------------------------------
    # Listing
    # -----------------------------------------------------------------------

    def list_dir(self, url):
        """Return [(name, url, is_dir)] for entries directly under url."""
        resp = self.get(url)
        p = LinkParser()
        p.feed(resp.text)
        base = urlsplit(url)
        seen, entries = set(), []
        for href in p.links:
            full = urlsplit(urljoin(url, href))
            if full.netloc != base.netloc or full.query or not full.path.startswith(base.path):
                continue
            rest = full.path[len(base.path):]
            # only direct children: "name" or "name/"
            if not rest or "/" in rest.rstrip("/"):
                continue
            clean = urlunsplit((full.scheme, full.netloc, full.path, "", ""))
            if clean in seen:
                continue
            seen.add(clean)
            entries.append((unquote(rest.rstrip("/")), clean, rest.endswith("/")))
        return entries

    def walk(self, url, rel=""):
        """Yield (relative_path, url) for every file below url."""
        for name, u, is_dir in self.list_dir(url):
            if is_dir:
                yield from self.walk(u, os.path.join(rel, name))
            else:
                yield os.path.join(rel, name), u

    # -----------------------------------------------------------------------
    # Download
    # -----------------------------------------------------------------------

    def download_file(self, url, dest):
        os.makedirs(os.path.dirname(dest) or ".", exist_ok=True)
        part = dest + ".part"
        have = os.path.getsize(part) if os.path.exists(part) else 0
        # Ask for the file as-is: with gzip transfer encoding Content-Length is
        # the compressed size and ranges/resume do not line up with the file.
        headers = {"Accept-Encoding": "identity"}
        if have:
            headers["Range"] = f"bytes={have}-"

        try:
            resp = self.get(url, stream=True, headers=headers)
        except requests.HTTPError as e:
            if have and e.response is not None and e.response.status_code == 416:
                os.replace(part, dest)  # .part was already complete
                return
            raise
        with resp:
            encoded = resp.headers.get("Content-Encoding", "identity").lower() not in ("", "identity")
            if have and resp.status_code == 206 and not encoded:
                total = have + int(resp.headers.get("Content-Length", 0))
                mode = "ab"
            else:
                have, mode = 0, "wb"
                # requests decodes gzip, so Content-Length is not the file size then
                total = 0 if encoded else int(resp.headers.get("Content-Length", 0))

            done, start, last = have, time.time(), 0
            with open(part, mode) as fh:
                for chunk in resp.iter_content(CHUNK):
                    fh.write(chunk)
                    done += len(chunk)
                    now = time.time()
                    if now - last > 0.5:
                        last = now
                        _progress(os.path.basename(dest), done, total, (done - have) / max(now - start, 1e-6))
            _progress(os.path.basename(dest), done, total, (done - have) / max(time.time() - start, 1e-6))
            print()
        if total and done != total:
            raise IOError(f"Incomplete download of {dest}: {done}/{total} bytes (rerun to resume)")
        os.replace(part, dest)


def _human(n):
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or unit == "TB":
            return f"{n:.1f}{unit}" if unit != "B" else f"{n}B"
        n /= 1024


def _progress(name, done, total, speed):
    if total:
        pct = done * 100 / total
        bar = "#" * int(pct / 4)
        line = f"  {name[:40]:40} [{bar:25}] {pct:5.1f}% {_human(done)}/{_human(total)} {_human(speed)}/s"
    else:
        line = f"  {name[:40]:40} {_human(done)} {_human(speed)}/s"
    sys.stdout.write("\r" + line[:150].ljust(150))
    sys.stdout.flush()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(CHUNK), b""):
            h.update(chunk)
    return h.hexdigest()


def place(src, dst):
    """Hard-link src to dst (copy if linking is not possible), replacing dst."""
    if os.path.exists(dst):
        if os.path.samefile(src, dst):
            return
        os.remove(dst)
    os.makedirs(os.path.dirname(dst) or ".", exist_ok=True)
    try:
        os.link(src, dst)
    except OSError:
        if not place.warned:
            place.warned = True
            print("  note: hard links not supported here, copying files instead (uses more disk space)")
        shutil.copy2(src, dst)


place.warned = False


def disk_usage(path):
    """(real bytes, apparent bytes) below path; hard-linked files count once in real."""
    seen, real, apparent = set(), 0, 0
    for root, _, fnames in os.walk(path):
        for f in fnames:
            st = os.stat(os.path.join(root, f))
            apparent += st.st_size
            if (st.st_dev, st.st_ino) not in seen:
                seen.add((st.st_dev, st.st_ino))
                real += st.st_size
    return real, apparent


# ---------------------------------------------------------------------------
# Release / variant / manifest selection
# ---------------------------------------------------------------------------

def list_releases(share):
    """Return [(series, release_name, url)] for both Ubuntu series folders."""
    releases = []
    for series in SERIES:
        try:
            entries = share.list_dir(share.base_url + series + "/")
        except requests.HTTPError as e:
            print(f"  warning: cannot list {series}/: {e}")
            continue
        releases += [(series, name, u) for name, u, is_dir in entries if is_dir]
    return releases


def match_release(releases, text):
    """Resolve '12', 'ubuntu-24.04-x18', 'x18 of 24.04', '26.04 x09' to one release."""
    text = text.strip().lower()
    if text.isdigit():
        i = int(text)
        if not 1 <= i <= len(releases):
            raise ValueError(f"{i} is out of range 1-{len(releases)}")
        return releases[i - 1]
    exact = [r for r in releases if r[1].lower() == text.rstrip("/")]
    if exact:
        return exact[0]
    tag = re.search(r"(?<![\w.])x\d+(?:\.\d+)?\b", text)
    ver = re.search(r"\d\d\.\d\d", text)
    if not tag:
        raise ValueError(f"cannot understand '{text}' (try e.g. 'x18 of 24.04' or a number)")
    found = [r for r in releases if r[1].lower().endswith("-" + tag.group(0))
             and (not ver or ver.group(0) in r[0] or ver.group(0) in r[1])]
    if not found:
        raise ValueError(f"no release matches '{text}'")
    if len(found) > 1:
        raise ValueError(f"'{text}' is ambiguous: {', '.join(r[1] for r in found)} (add the series, e.g. 'of 24.04')")
    return found[0]


def choose_release(releases, preset=None):
    if preset:
        return match_release(releases, preset)
    n = 0
    for series in SERIES:
        print(f"\n=== {series} ===")
        rows = [r for r in releases if r[0] == series]
        if not rows:
            print("  (none)")
        for r in rows:
            n += 1
            print(f"  {n:3}) {r[1]}")
    while True:
        text = input("\nSelect a build (number, or e.g. 'x18 of 24.04' / 'x09 of 26.04'): ")
        if not text.strip():
            continue
        try:
            return match_release(releases, text)
        except ValueError as e:
            print(f"Invalid selection: {e}")


def choose_variant(share, release_url, preset=None):
    dirs = [(name, u) for name, u, is_dir in share.list_dir(release_url) if is_dir]
    variants = [d for d in dirs if re.search(r"desktop|server", d[0], re.I)] or dirs
    if not variants:
        raise RuntimeError(f"No desktop/server folders found under {release_url}")
    if preset:
        hit = [v for v in variants if preset.lower() in v[0].lower()]
        if not hit:
            raise ValueError(f"variant '{preset}' not found; available: {', '.join(v[0] for v in variants)}")
        return hit[0]
    print("\nAvailable versions:")
    for i, (name, _) in enumerate(variants, 1):
        print(f"  {i}) {name}")
    while True:
        text = input("Download desktop or server? ").strip().lower()
        if text.isdigit() and 1 <= int(text) <= len(variants):
            return variants[int(text) - 1]
        hit = [v for v in variants if text and v[0].lower().startswith(text)]
        if len(hit) == 1:
            return hit[0]
        print("Please enter one of: " + ", ".join(v[0] for v in variants))


def find_manifests(share, variant_url):
    """Return [(relative_path, url)] of the *.yaml manifests of a variant."""
    try:
        files = list(share.walk(variant_url + "manifests/"))
    except requests.HTTPError:
        print("  no manifests/ folder, searching the whole variant folder for *.yaml")
        files = list(share.walk(variant_url))
    return sorted(f for f in files if f[0].lower().endswith((".yaml", ".yml")))


def parse_manifest(path):
    """Return [(url, sha256 or None)] from a manifest's 'urls:' list."""
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    if yaml:
        data = yaml.safe_load(text) or {}
        items = data.get("urls", []) if isinstance(data, dict) else []
        return [(str(i["url"]).strip(), (i.get("sha256sum") or "").strip().lower() or None)
                for i in items if isinstance(i, dict) and i.get("url")]
    entries = []
    for line in text.splitlines():
        m = re.match(r"\s*-?\s*url:\s*['\"]?([^'\"\s]+)", line)
        if m:
            entries.append([m.group(1), None])
            continue
        m = re.match(r"\s*sha256sum:\s*['\"]?([0-9a-fA-F]{64})", line)
        if m and entries:
            entries[-1][1] = m.group(1).lower()
    return [tuple(e) for e in entries]


# ---------------------------------------------------------------------------
# Building the flat image
# ---------------------------------------------------------------------------

class Builder:
    def __init__(self, share, variant_url, work_dir):
        self.share = share
        self.variant_url = variant_url
        self.work_dir = work_dir
        self.cache = os.path.join(work_dir, ".downloads")
        self._fetched = {}
        self._top_files = None
        self._share_index = None

    def _share_copies(self, name):
        """URLs of `name` on the share: directly in the desktop/server folder
        (where the manifest files live), else anywhere below it."""
        if self._top_files is None:
            self._top_files = {n: u for n, u, is_dir in self.share.list_dir(self.variant_url) if not is_dir}
        if name in self._top_files:
            return [self._top_files[name]]
        if self._share_index is None:
            print(f"  {name} not in {self.variant_url}, searching its subfolders...")
            self._share_index = {}
            for rel, u in self.share.walk(self.variant_url):
                if not rel.startswith("manifests" + os.sep):
                    self._share_index.setdefault(os.path.basename(rel), []).append(u)
        # Last resort: the listing may hide it, so try the direct URL too.
        return self._share_index.get(name) or [self.variant_url + quote(name)]

    def _download_verified(self, url, dest, sha):
        resumed = os.path.exists(dest + ".part")
        self.share.download_file(url, dest)
        if sha:
            print(f"  verifying sha256 of {os.path.basename(dest)}...")
            got = sha256_file(dest)
            if got != sha:
                os.remove(dest)
                if resumed:  # a stale .part from an earlier run: start over once
                    print("  sha256 mismatch after resuming, downloading again from scratch")
                    return self._download_verified(url, dest, sha)
                raise IOError(f"sha256 mismatch for {url}: expected {sha}, got {got}")

    def fetch(self, url, sha):
        """Download a manifest entry once into the cache (verifying sha256) and
        return the local path.

        The common files (dtb.bin, rawprogram0*.xml, *.img.xz) are taken from
        the release's desktop/server folder on the share; the per-target
        *-nhlos-bins.tar.gz from the manifest URL. The other place is only
        tried if that fails.
        """
        if url in self._fetched:
            return self._fetched[url]
        name = os.path.basename(unquote(urlparse(url).path))
        dest = os.path.join(self.cache, (sha or "no-sha256")[:16], name)
        if os.path.exists(dest):
            if not sha or sha256_file(dest) == sha:
                print(f"  {name}: already downloaded")
                self._fetched[url] = dest
                return dest
            os.remove(dest)

        from_manifest = name.endswith(NHLOS_SUFFIX)
        stages = [lambda: [url], lambda: self._share_copies(name)]
        tried = []
        for stage in (stages if from_manifest else stages[::-1]):
            for src in stage():
                if src in tried:
                    continue
                tried.append(src)
                print(f"  {name} <- {src}")
                try:
                    self._download_verified(src, dest, sha)
                    self._fetched[url] = dest
                    return dest
                except (requests.HTTPError, requests.ConnectionError, IOError) as e:
                    code = getattr(getattr(e, "response", None), "status_code", None)
                    print(f"  failed ({f'HTTP {code}' if code else e}), trying the next location")
        raise RuntimeError(f"Could not download {name} from: " + ", ".join(tried))

    def decompress_xz(self, src):
        dst = src[:-3]
        if os.path.exists(dst):
            return dst
        print(f"  decompressing {os.path.basename(src)}...")
        tmp = dst + ".part"
        done, last = 0, 0
        with lzma.open(src) as fin, open(tmp, "wb") as fout:
            for chunk in iter(lambda: fin.read(CHUNK), b""):
                fout.write(chunk)
                done += len(chunk)
                if time.time() - last > 0.5:
                    last = time.time()
                    sys.stdout.write(f"\r    {_human(done)} written".ljust(30))
                    sys.stdout.flush()
        print(f"\r    {_human(done)} written".ljust(30))
        os.replace(tmp, dst)
        return dst

    def build(self, manifest_path):
        name = re.sub(r"\.ya?ml$", "", os.path.basename(manifest_path), flags=re.I)
        out = os.path.join(self.work_dir, name)
        print(f"\n##### {name}")
        entries = parse_manifest(manifest_path)
        if not entries:
            raise RuntimeError(f"No urls found in manifest {manifest_path}")

        # 1) download every listed file and drop it into the manifest folder;
        #    the rootfs image is unpacked once in the cache and only placed in
        #    the partition folders that need it (see IMG_PARTITIONS)
        files, images = {}, {}
        for url, sha in entries:
            local = self.fetch(url, sha)
            fname = os.path.basename(local)
            if fname.endswith(".img.xz"):
                img = self.decompress_xz(local)
                images[os.path.basename(img)] = img
                continue
            place(local, os.path.join(out, fname))
            files[fname] = os.path.join(out, fname)
        # images placed here by older versions of this script
        for old in glob.glob(os.path.join(out, "*.img")) + glob.glob(os.path.join(out, "*.img.xz")):
            os.remove(old)

        # 2) unpack the headless (nhlos) build
        tarballs = [f for f in files if f.endswith(NHLOS_SUFFIX)] or \
                   [f for f in files if f.endswith((".tar.gz", ".tgz"))]
        if not tarballs:
            raise RuntimeError(f"No *-nhlos-bins.tar.gz in manifest {manifest_path}")
        nhlos = extract_tar(files[tarballs[0]], out)

        # 3) assemble the partition_* folders
        missing = assemble(out, nhlos, files, images)
        return out, nhlos, missing


def extract_tar(src, out_dir):
    """Extract src into out_dir/<archive name without .tar.gz>/ and return that path."""
    name = re.sub(r"\.(tar\.gz|tgz)$", "", os.path.basename(src))
    target = os.path.join(out_dir, name)
    # Always re-extract (it is small) so every run starts from a clean tree.
    stale = os.path.join(out_dir, f".{name}.extracted")  # marker of older versions
    if os.path.exists(stale):
        os.remove(stale)
    print(f"  extracting {os.path.basename(src)}...")
    tmp = target + ".tmp"
    for d in (target, tmp):
        if os.path.exists(d):
            shutil.rmtree(d)
    os.makedirs(tmp)
    with tarfile.open(src) as tf:
        if hasattr(tarfile, "data_filter"):
            tf.extractall(tmp, filter="data")
        else:
            root = os.path.realpath(tmp)
            for m in tf.getmembers():
                p = os.path.realpath(os.path.join(tmp, m.name))
                if not (p == root or p.startswith(root + os.sep)) or m.issym() or m.islnk() or m.isdev():
                    raise RuntimeError(f"Refusing unsafe tar member {m.name!r} in {src}")
            tf.extractall(tmp)
    top = os.listdir(tmp)
    if len(top) == 1 and os.path.isdir(os.path.join(tmp, top[0])):
        os.replace(os.path.join(tmp, top[0]), target)
        os.rmdir(tmp)
    else:
        os.replace(tmp, target)
    return target


def rawprogram_filenames(xml_path):
    """Unique, ordered filename="..." values of <program> entries."""
    names = []
    try:
        values = [el.get("filename", "") for el in ET.parse(xml_path).getroot().iter("program")]
    except ET.ParseError:
        with open(xml_path, encoding="utf-8", errors="replace") as fh:
            values = re.findall(r'<program\b[^>]*\bfilename="([^"]*)"', fh.read())
    for v in values:
        v = v.strip()
        if v and v not in names:
            names.append(v)
    return names


def image_partitions(nhlos_dir):
    name = os.path.basename(nhlos_dir).lower()
    for key, parts in IMG_PARTITIONS:
        if key.lower() in name:
            return parts
    print(f"  note: unknown target {os.path.basename(nhlos_dir)}, rootfs image goes to "
          f"{', '.join(DEFAULT_IMG_PARTITIONS)} only (edit IMG_PARTITIONS to change)")
    return DEFAULT_IMG_PARTITIONS


def assemble(manifest_dir, nhlos_dir, files, images):
    """Populate every partition_* folder; return {partition: [missing files]}."""
    parts = sorted(d for d in glob.glob(os.path.join(nhlos_dir, "partition_*")) if os.path.isdir(d))
    if not parts:
        raise RuntimeError(f"No partition_* folders in {nhlos_dir}")

    # a) Canonical's rawprogram0 files go into the matching storage folders
    #    (rawprogram0_emmc.xml only for EMMC_TARGETS)
    nhlos_name = os.path.basename(nhlos_dir)
    emmc = any(t.lower() in nhlos_name.lower() for t in EMMC_TARGETS)
    for src_name, part_name in (("rawprogram0.xml", "partition_ufs"), ("rawprogram0_emmc.xml", "partition_emmc")):
        part = os.path.join(nhlos_dir, part_name)
        if src_name == "rawprogram0_emmc.xml" and not emmc:
            print(f"  {src_name}: skipped (only used for {', '.join(EMMC_TARGETS)})")
            continue
        if src_name not in files:
            print(f"  warning: {src_name} not in manifest, {part_name} left as is")
            continue
        if not os.path.isdir(part):
            print(f"  warning: {part_name} not found in {nhlos_name}, skipping {src_name}")
            continue
        dst = os.path.join(part, src_name)
        place(files[src_name], dst)
        # rawprogram0_emmc.xml replaces the nhlos' own LUN0 layout (which
        # references efi.bin/system.img); keep that one aside, not flashed.
        own = os.path.join(part, "rawprogram0.xml")
        if src_name != "rawprogram0.xml" and os.path.isfile(own):
            os.replace(own, own + ".orig")
        print(f"  {src_name} -> {os.path.relpath(dst, manifest_dir)}")

    # Where referenced files are looked up, in priority order.
    lookup = [manifest_dir, nhlos_dir]
    for root, dirs, _ in os.walk(nhlos_dir):
        dirs[:] = sorted(d for d in dirs if not (root == nhlos_dir and d.startswith("partition_")))
        if root != nhlos_dir:
            lookup.append(root)

    def find(fname):
        for d in lookup:
            p = os.path.join(d, fname)
            if os.path.isfile(p):
                return p
        return None

    # b) the rootfs image, only where it is needed
    img_parts = image_partitions(nhlos_dir)
    for pname in img_parts:
        part = os.path.join(nhlos_dir, pname)
        if not os.path.isdir(part):
            print(f"  warning: {pname} not found, rootfs image not placed there")
            continue
        for img_name, img in images.items():
            place(img, os.path.join(part, img_name))
            print(f"  {img_name} -> {os.path.relpath(part, manifest_dir)}")

    # c) copy every file referenced by rawprogram*.xml next to it
    missing = {}
    for part in parts:
        pname = os.path.basename(part)
        needed = []
        for xml in sorted(glob.glob(os.path.join(part, "rawprogram*.xml"))):
            needed += [f for f in rawprogram_filenames(xml) if f not in needed]
        copied = 0
        for fname in needed:
            if os.path.isabs(fname) or ".." in fname.replace("\\", "/").split("/"):
                print(f"  warning: {pname}: skipping suspicious filename {fname!r}")
                continue
            if os.path.isfile(os.path.join(part, fname)) or fname in images:
                continue  # images were placed (or deliberately left out) above
            src = find(fname)
            if src:
                place(src, os.path.join(part, fname))
                copied += 1
            else:
                missing.setdefault(pname, []).append(fname)
        print(f"  {pname}: {len(needed)} referenced file(s), {copied} copied"
              + (f", {len(missing[pname])} MISSING" if pname in missing else ""))

    # d) device programmer into every partition_* folder
    found_any = False
    for prog in PROGRAMMERS:
        src = find(prog) or next((os.path.join(p, prog) for p in parts if os.path.isfile(os.path.join(p, prog))), None)
        if not src:
            continue
        found_any = True
        for part in parts:
            place(src, os.path.join(part, prog))
        print(f"  device programmer {prog} -> all partition_* folders")
    if not found_any:
        print(f"  warning: no device programmer ({', '.join(PROGRAMMERS)}) found")
        missing.setdefault("device programmer", []).extend(PROGRAMMERS)
    return missing


def check_free_space(path):
    os.makedirs(path, exist_ok=True)
    free = shutil.disk_usage(path).free
    print(f"\nFree space at {os.path.abspath(path)}: {_human(free)}")
    if free >= MIN_FREE_BYTES:
        return True
    print(f"WARNING: at least {_human(MIN_FREE_BYTES)} free is required, the build can be as big as 50 GB.")
    return input("Continue anyway? [y/N] ").strip().lower() in ("y", "yes")


def check_windows_long_paths(path):
    """The flat build nests long names; warn if Windows' 260-char limit may hit."""
    if os.name != "nt":
        return True
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SYSTEM\CurrentControlSet\Control\FileSystem") as k:
            if winreg.QueryValueEx(k, "LongPathsEnabled")[0] == 1:
                return True
    except OSError:
        pass
    if len(os.path.abspath(path)) + WINDOWS_PATH_HEADROOM < 260:
        return True
    print(f"\nWARNING: Windows long paths are disabled and {os.path.abspath(path)} is too deep;\n"
          "the flat build has paths over 260 characters, so extraction/copy will likely fail.\n"
          "Either use a short output folder, e.g.  -o C:\\oem\n"
          "or enable long paths (PowerShell as Administrator, then open a new terminal):\n"
          '  New-ItemProperty -Path "HKLM:\\SYSTEM\\CurrentControlSet\\Control\\FileSystem" '
          "-Name LongPathsEnabled -Value 1 -PropertyType DWORD -Force")
    return input("Continue anyway? [y/N] ").strip().lower() in ("y", "yes")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def print_banner():
    print("=" * 72)
    print(" Carmel OEM share build downloader")
    print("   --email    : the email of your Ubuntu One account (login.ubuntu.com)")
    print("   --password : the password of your Ubuntu One account")
    print("=" * 72)


def run(share, args):
    # Listing the share root logs in if needed and verifies access.
    share.list_dir(share.base_url)

    releases = list_releases(share)
    if not releases:
        raise RuntimeError(f"No releases found under {', '.join(SERIES)}")
    series, release, release_url = choose_release(releases, args.release)
    variant, variant_url = choose_variant(share, release_url, args.variant)
    print(f"\nSelected: {series}/{release}/{variant}")

    manifests = find_manifests(share, variant_url)
    if not manifests:
        raise RuntimeError(f"No manifests found under {variant_url}")
    print(f"\nFound {len(manifests)} manifest(s):")
    keep = []
    for rel, u in manifests:
        skip = next((why for board, why in SKIP_MANIFESTS
                     if re.search(rf"[-_]{board}\.ya?ml$", rel, re.I)), None)
        print(f"  - {rel}" + (f"   (skipped: {skip})" if skip else ""))
        if not skip:
            keep.append((rel, u))
    manifests = keep
    if not manifests:
        raise RuntimeError("All manifests were skipped")

    work_dir = os.path.join(args.output, release, variant)
    if not check_free_space(work_dir):
        sys.exit("Aborted: not enough free disk space.")
    if not check_windows_long_paths(work_dir):
        sys.exit("Aborted: choose a shorter --output folder or enable long paths.")

    print("\nDownloading manifests...")
    local_manifests = []
    for rel, u in manifests:
        dest = os.path.join(work_dir, "manifests", rel)
        share.download_file(u, dest)
        local_manifests.append(dest)

    builder = Builder(share, variant_url, work_dir)
    results = [builder.build(m) for m in local_manifests]

    print("\n" + "=" * 72)
    print(f" COMPLETED: {series}/{release}/{variant}")
    print("=" * 72)
    for out, _, missing in results:
        for part, names in missing.items():
            print(f"  WARNING {os.path.basename(out)} {part}: missing {', '.join(names)}")
    real, apparent = disk_usage(work_dir)
    cache_free = sum(st.st_size for st in (os.stat(os.path.join(r, f))
                                           for r, _, fs in os.walk(os.path.join(work_dir, ".downloads"))
                                           for f in fs) if st.st_nlink == 1)
    print(f"\nDisk space used: {_human(real)} in {os.path.abspath(work_dir)}")
    if apparent > real * 1.05:
        print(f"  (Explorer/du may show up to {_human(apparent)}: hard-linked files are counted once per folder)")
    print(f"  deleting the .downloads cache would free {_human(cache_free)} "
          "(keep it to rerun without downloading again)")
    print_flash_paths(results)


def print_flash_paths(results):
    print("\nPlease flash the below builds from below paths")
    shown = set()
    for keys, label, parts in FLASH_GROUPS:
        hits = [(out, nhlos) for out, nhlos, _ in results
                if any(k.lower() in os.path.basename(nhlos).lower() for k in keys)]
        if not hits:
            continue
        print(f"{label}:")
        for out, nhlos in hits:
            shown.add(out)
            for part in parts:
                path = os.path.join(os.path.abspath(nhlos), part) + os.sep
                print(f"  {path}" + ("" if os.path.isdir(path) else "   (folder not found)"))
    for out, nhlos, _ in results:  # targets not listed in FLASH_GROUPS
        if out not in shown:
            print(f"{os.path.basename(nhlos)}:")
            for path in sorted(glob.glob(os.path.join(os.path.abspath(nhlos), "partition_*"))):
                print(f"  {path}{os.sep}")


def main():
    ap = argparse.ArgumentParser(
        description="Download a Carmel Ubuntu build from oem-share.canonical.com and create flat builds",
        epilog="Example: python oem_share_download.py --login --email me@example.com --password '***'")
    ap.add_argument("--login", action="store_true",
                    help="log in again with --email/--password instead of reusing the cached session")
    ap.add_argument("--email", help="Ubuntu One account email (or $OEM_SHARE_EMAIL)")
    ap.add_argument("--password", help="Ubuntu One account password (or $OEM_SHARE_PASSWORD, else prompted)")
    ap.add_argument("-o", "--output", default="downloads", help="output directory (default: ./downloads)")
    ap.add_argument("--release", help="build to download without asking, e.g. 'x18 of 24.04' or 'ubuntu-26.04-x09'")
    ap.add_argument("--variant", help="'desktop' or 'server' without asking")
    ap.add_argument("--url", default=SHARE_URL, help=f"share URL (default: {SHARE_URL})")
    ap.add_argument("--ca-bundle", help="PEM file with extra trusted root CA(s), e.g. a corporate proxy CA")
    ap.add_argument("--cookie-file", default=DEFAULT_COOKIE_FILE, help="where to cache the login session")
    ap.add_argument("--logout", action="store_true", help="delete the cached session and exit")
    args = ap.parse_args()

    print_banner()
    share = OemShare(args.url, args.cookie_file, args.email, args.password, args.ca_bundle)
    if args.logout:
        share.logout()
        print("Cached session removed.")
        return

    try:
        if args.login:
            share.logout()
            share.login()
        run(share, args)
    except LoginError as e:
        print(f"\nError: {e}")
        print(ACCOUNT_HELP)
        sys.exit(1)
    except KeyboardInterrupt:
        print("\nInterrupted (partial downloads are kept as .part and will resume).")
        sys.exit(130)
    except requests.exceptions.SSLError as e:
        print(f"\nSSL error: {e}")
        first = ("  - truststore is active, so the proxy CA is not in the OS store either;\n"
                 "    get it from IT / export it and use --ca-bundle below."
                 if truststore else
                 "  - Recommended: pip install truststore   (then rerun; the OS certificate\n"
                 "    store is used, which already trusts your company proxy on Windows)")
        print(SSL_HELP.format(first=first))
        sys.exit(1)
    except requests.RequestException as e:
        sys.exit(f"Network error: {e}")
    except (RuntimeError, ValueError, IOError) as e:
        sys.exit(f"Error: {e}")


if __name__ == "__main__":
    main()
