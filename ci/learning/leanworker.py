"""A long-lived Lean worker in the environment image, and the evaluator's side of it.

The selection cycle runs on a GitHub-hosted runner, which has neither a built core nor Lean. The
worker runs Lean there anyway: inside the environment image (the core built at `/core`), as a
container started with the hardening of the `certify` job (no network, read-only root, all
capabilities dropped but SETUID/SETGID/CHOWN/FOWNER, no new privileges, Lean as uid 1000), with
the base checkout read only at `/base` (it runs the base branch's `ci/`) and one host directory at
`/io`. The evaluator (`cycle`, `calibrate`, `anchor` with `--lean-worker DIR`) talks to it through
a file queue in that directory:

    /io/requests/<id>.json    written by the host, atomically (a temporary `.<id>.tmp`, renamed)
    /io/responses/<id>.json   written by the worker (root in the container), atomically
    /io/responses/_heartbeat.json   rewritten every few seconds while the worker lives

Request kinds (`sigaba.learning.lean-worker-request.v1`, exact keys, sizes capped):

* `sample`: a generator record's fields (role, family_id, generator_id, version, path, levels,
  seed_bits), a level and a seed; the worker answers the kernel-linked descriptor bits
  (`evaluate.LeanSampler`: one workspace per generator version, built once, locked, cached), or a
  generation error;
* `verify`: the fields of the `SolverRequest` the verifier reads (not the notebook, which it never
  reads), the profile's `lean_seconds` and the solution `{module_text, theorem}` (`module_text` at
  most 1 MiB of UTF-8); the worker answers `evaluate.LeanTaskVerifier`'s result, from a fresh
  workspace each time, with every Lean step inside the `lean_seconds` deadline;
* `ping` and `stop`.

Requests are processed one at a time, in the order of their ids (`<time_ns><random>`). The
evaluator owns the randomness and the seeds; the worker only runs Lean on what it is given.

Failure rules (spec 8, unchanged): a timeout, a dead worker (stale heartbeat) or a malformed
response is an infrastructure error. For sampling it raises `GenerationError` (the engine retries on
the same frozen seed, never resamples); for verification it is the verdict `error` (the engine
retries the same task, then stops the run as `infra_error`). A malformed response never counts as
accepted.

Why Lean cannot write `/io` (the queue is the only channel out of the sandbox):

* The host creates `/io`, `/io/requests` and `/io/responses` with mode 0755, owned by the runner's
  user. Lean runs as uid 1000 (`SIGABA_LEAN_UID`), which must not be that user: the worker refuses
  to start when any of the three is owned by Lean's uid, writable by group or others, or a symlink.
  For uid 1000 they are then read only.
* The worker is root without CAP_DAC_OVERRIDE, so it cannot write a directory of the runner's user
  either. At start it uses CAP_CHOWN to give `/io/responses` to root (mode 0755): root can write
  responses there, the host (others: r-x) can read them, Lean cannot write. Responses are mode 0644,
  written to a temporary file and renamed, only after every Lean process of the request was killed
  (`lean_iface.Workspace.run` kills all of uid 1000's processes after each step), so no Lean
  process outlives the request that started it.
* Requests stay the host's: the worker only reads them (they are 0644) and remembers which it has
  answered; it deletes nothing. The host cannot delete responses afterwards (the runner is
  ephemeral; a self-hosted runner removes the directory with `docker run ... rm`, or keeps it).
* No secret reaches the container: the model's token is given only to the step that runs the
  cycle, the `docker run` command passes only fixed variables, and the queue carries Lean text.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import stat
import sys
import threading
import time
import uuid
from pathlib import Path
from typing import Callable

from . import evaluate as EV, lean_iface as LI, notebooks as NB

REQUEST_SCHEMA = "sigaba.learning.lean-worker-request.v1"
RESPONSE_SCHEMA = "sigaba.learning.lean-worker-response.v1"
KINDS = ("ping", "stop", "sample", "verify")
ID_RE = re.compile(r"[0-9a-f]{16,64}")
HEARTBEAT = "_heartbeat.json"
HEARTBEAT_EVERY = 5.0          # seconds between heartbeats
HEARTBEAT_STALE = 90.0         # a heartbeat older than this: the worker is dead
MAX_REQUEST_BYTES = 4 << 20
MAX_RESPONSE_BYTES = 1 << 20
MAX_MODULE_BYTES = 1 << 20     # a solution's module_text (UTF-8)
MAX_THEOREM = 1024
MAX_BITS = 1 << 20
MAX_NAME = 512
MAX_REASON = 2000
# The host's bounds. A sample builds the generator once (then sample + link): three Lean steps
# of at most the worker's `--timeout` (default SAMPLE_STEP_SECONDS) each, below SAMPLE_WAIT.
SAMPLE_STEP_SECONDS = 1000
SAMPLE_WAIT = 3600.0
# A verification's Lean steps share the profile's `lean_seconds`; the host waits that long plus
# this slack (workspace setup, the lock walk, killing Lean's processes).
VERIFY_SLACK = 300.0
CONTROL_WAIT = 300.0
VERDICTS = ("accepted", "rejected", "wrong_target", "error")

# The container: the certify job's hardening; only fixed variables, never the host's environment.
LEAN_UID = 1000
CONTAINER_FLAGS = ("--network", "none", "--read-only", "--cap-drop", "ALL",
                   "--cap-add", "SETUID", "--cap-add", "SETGID", "--cap-add", "CHOWN",
                   "--cap-add", "FOWNER", "--security-opt", "no-new-privileges",
                   "--user", "0:0", "-e", f"SIGABA_LEAN_UID={LEAN_UID}",
                   "-e", "PYTHONDONTWRITEBYTECODE=1",
                   "--tmpfs", "/work:rw,exec,size=10g,mode=1777",
                   "--tmpfs", "/tmp:rw,exec,size=2g,mode=1777")


class ProtocolError(ValueError):
    pass


# -- shapes ----------------------------------------------------------------------------------------


def _str(v, name: str, pattern: str | None = None, cap: int = MAX_NAME) -> str:
    if not isinstance(v, str) or len(v) > cap or (pattern and not re.fullmatch(pattern, v)):
        raise ProtocolError(f"bad {name}")
    return v


def _int(v, name: str, lo: int, hi: int) -> int:
    if not isinstance(v, int) or isinstance(v, bool) or not lo <= v <= hi:
        raise ProtocolError(f"bad {name}")
    return v


def _keys(d, want: set, name: str) -> dict:
    if not isinstance(d, dict) or set(d) != want:
        raise ProtocolError(f"bad {name} keys")
    return d


IDENT = r"[a-z0-9]+(-[a-z0-9]+)*"
LEAN_NAME = r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*"
GEN_KEYS = {"role", "family_id", "generator_id", "version", "path", "levels", "seed_bits"}
VERIFY_KEYS = {"role", "family_id", "lean_family", "lean_module", "descriptor_bits", "target",
               "notebook_sha256", "lean_seconds"}


def check_request(req, rid: str) -> dict:
    """The request, or ProtocolError. Strict: exact keys, types, patterns and sizes."""
    if not isinstance(req, dict) or req.get("schema") != REQUEST_SCHEMA or req.get("id") != rid:
        raise ProtocolError("bad schema or id")
    kind = req.get("kind")
    if kind in ("ping", "stop"):
        _keys(req, {"schema", "id", "kind"}, "request")
        return req
    if kind == "sample":
        _keys(req, {"schema", "id", "kind", "generator", "level", "seed"}, "request")
        g = _keys(req["generator"], GEN_KEYS, "generator")
        role = _str(g["role"], "role")
        if role not in NB.ROLES:
            raise ProtocolError("bad role")
        fam, gid = _str(g["family_id"], "family_id", IDENT), _str(g["generator_id"],
                                                                 "generator_id", IDENT)
        ver = _int(g["version"], "version", 1, 9999)
        if g["path"] != f"generators/{role}/{fam}/{gid}/v{ver:04d}":
            raise ProtocolError("bad generator path")
        levels = _int(g["levels"], "levels", 1, 64)
        k = _int(g["seed_bits"], "seed_bits", 1, 4096)
        _int(req["level"], "level", 0, levels - 1)
        _str(req["seed"], "seed", rf"[01]{{{k}}}", 4096)
        return req
    if kind == "verify":
        _keys(req, {"schema", "id", "kind", "request", "solution"}, "request")
        r = _keys(req["request"], VERIFY_KEYS, "verify request")
        if r["role"] not in NB.ROLES:
            raise ProtocolError("bad role")
        _str(r["family_id"], "family_id", IDENT)
        _str(r["lean_family"], "lean_family", LEAN_NAME)
        _str(r["lean_module"], "lean_module", LEAN_NAME)
        _str(r["descriptor_bits"], "descriptor_bits", r"[01]*", MAX_BITS)
        _str(r["target"], "target", None, MAX_BITS + 2 * MAX_NAME)
        _str(r["notebook_sha256"], "notebook_sha256", r"(sha256:)?[0-9a-f]{64}")
        _int(r["lean_seconds"], "lean_seconds", 1, 86400)
        s = _keys(req["solution"], {"module_text", "theorem"}, "solution")
        if not isinstance(s["module_text"], str) or \
                len(s["module_text"].encode("utf-8", "surrogatepass")) > MAX_MODULE_BYTES:
            raise ProtocolError("bad or oversized module_text")
        _str(s["theorem"], "theorem", None, MAX_THEOREM)
        return req
    raise ProtocolError("unknown kind")


def check_verify_result(v) -> dict:
    """A verifier result with exactly the fields the engine reads, or ProtocolError."""
    _keys(v, {"verdict", "theorem_sha256", "certified_value"}, "result")
    if v["verdict"] not in VERDICTS:
        raise ProtocolError("bad verdict")
    th = v["theorem_sha256"]
    if th is not None and not (isinstance(th, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", th)):
        raise ProtocolError("bad theorem_sha256")
    val = v["certified_value"]
    if val is not None:
        _keys(val, {"kind", "value"}, "certified_value")
        if val["kind"] not in ("N", "c") or not isinstance(val["value"], int) or \
                isinstance(val["value"], bool):
            raise ProtocolError("bad certified_value")
    if v["verdict"] != "accepted" and val is not None:
        raise ProtocolError("a certified value without acceptance")
    return {"verdict": v["verdict"], "theorem_sha256": th, "certified_value": val}


# -- files -----------------------------------------------------------------------------------------


def write_atomic(d: Path, name: str, obj: dict, mode: int = 0o644) -> None:
    tmp = d / f".{name}.{uuid.uuid4().hex}.tmp"
    data = json.dumps(obj, sort_keys=True).encode()
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        os.chmod(tmp, mode)              # whatever the umask
        os.replace(tmp, d / name)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def read_capped(p: Path, cap: int) -> bytes | None:
    """The file's bytes, or None (missing, a symlink, not a regular file, or above `cap`)."""
    try:
        fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    except OSError:
        return None
    with os.fdopen(fd, "rb") as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            return None
        data = f.read(cap + 1)
    return None if len(data) > cap else data


def prepare_io(io: Path) -> Path:
    """The host's side: `io`, `io/requests` and `io/responses`, mode 0755 (whatever the umask),
    owned by the runner's user. Refuses an existing non-empty directory or a symlink."""
    io = Path(io)
    if io.is_symlink():
        raise ProtocolError("the io directory is a symlink")
    io.mkdir(parents=True, exist_ok=True)
    if any(io.iterdir()):
        raise ProtocolError("the io directory is not empty")
    for d in (io, io / "requests", io / "responses"):
        d.mkdir(exist_ok=True)
        os.chmod(d, 0o755)
    return io


def secure_io(io: Path, lean_uid: int | None) -> None:
    """The worker's side, before serving: Lean's user must not own or be able to write any of the
    queue's directories; as root, `responses` becomes root's (CAP_CHOWN)."""
    for d in (io, io / "requests", io / "responses"):
        st = os.lstat(d)
        if not stat.S_ISDIR(st.st_mode):
            raise ProtocolError(f"{d} is not a directory")
        if lean_uid is not None and st.st_uid == lean_uid:
            raise ProtocolError(f"{d} is owned by Lean's uid {lean_uid}")
        if st.st_mode & 0o022:
            raise ProtocolError(f"{d} is writable by group or others")
    if hasattr(os, "geteuid") and os.geteuid() == 0:
        os.chown(io / "responses", 0, 0)
        os.chmod(io / "responses", 0o755)


# -- the worker ------------------------------------------------------------------------------------


def log(msg: str) -> None:
    sys.stderr.write(f"[lean-worker {time.strftime('%H:%M:%S')}] {msg}\n")
    sys.stderr.flush()


class _DeadlineWorkspace(LI.Workspace):
    """A workspace whose Lean steps share one deadline (a verification's `lean_seconds`)."""

    def __init__(self, *a, deadline: float, **kw):
        self.deadline = deadline
        super().__init__(*a, **kw)

    def run(self, *a, **kw):
        self.timeout = max(1.0, self.deadline - time.monotonic())
        return super().run(*a, **kw)


class Handlers:
    """What the worker does with valid requests: Lean in production, fakes in tests."""

    def __init__(self, base: Path, core: Path, workdir: Path, timeout: float = SAMPLE_STEP_SECONDS):
        from . import policy as POL
        self.base, self.core, self.work = Path(base), Path(core), Path(workdir)
        self.pol = POL.load_base(self.base)
        self.timeout = timeout
        self.sampler = EV.LeanSampler(
            lambda ns: LI.Workspace(self.work / "generators" / ns, self.core, timeout=timeout),
            self.base, self.pol)
        self.n = 0

    def sample(self, req: dict) -> str:
        from . import policy as POL
        g = dict(req["generator"])
        if POL.family(self.pol, g["family_id"]) is None:
            raise EV.GenerationError("the family is not in the base policy")
        if not (self.base / g["path"] / "manifest.json").is_file():
            raise EV.GenerationError("the generator is not in the base checkout")
        return self.sampler.sample(g, req["level"], req["seed"])

    def verify(self, req: dict) -> dict:
        r = req["request"]
        self.n += 1
        d = self.work / f"answer-{self.n:06d}"
        deadline = time.monotonic() + r["lean_seconds"]
        sreq = EV.SolverRequest(r["role"], {}, b"", r["notebook_sha256"], r["family_id"],
                                r["lean_family"], r["lean_module"], r["descriptor_bits"],
                                r["target"])
        try:
            return EV.LeanTaskVerifier(lambda: _DeadlineWorkspace(
                d, self.core, libs=("Answers",), deadline=deadline)).verify(sreq, req["solution"])
        finally:
            _remove(d)


def _remove(d: Path) -> None:
    """Best effort: Lean's build outputs (uid 1000's) are made removable first (CAP_FOWNER)."""
    for root, dirs, _ in os.walk(d):
        for x in dirs:
            try:
                os.chmod(os.path.join(root, x), 0o700)
            except OSError:
                pass
    shutil.rmtree(d, ignore_errors=True)


def handle(req: dict, h) -> dict:
    kind = req["kind"]
    out = {"schema": RESPONSE_SCHEMA, "id": req["id"], "kind": kind, "status": "ok"}
    if kind in ("ping", "stop"):
        return out
    if kind == "sample":
        try:
            bits = h.sample(req)
        except EV.GenerationError as e:
            return {**out, "status": "error", "error": "generation", "reason": str(e)[:MAX_REASON]}
        if not isinstance(bits, str) or not re.fullmatch(r"[01]*", bits) or len(bits) > MAX_BITS:
            return {**out, "status": "error", "error": "generation",
                    "reason": "malformed descriptor"}
        return {**out, "descriptor_bits": bits}
    res = check_verify_result(h.verify(req))
    return {**out, "result": res}


def serve(io: Path, handlers, poll: float = 0.2, lean_uid: int | None = None,
          heartbeat_every: float = HEARTBEAT_EVERY, max_requests: int | None = None) -> int:
    """Serve the queue until a `stop` request (or `max_requests`). Returns the number served."""
    io = Path(io)
    secure_io(io, lean_uid)
    reqs, resps = io / "requests", io / "responses"
    stopped = threading.Event()

    def beat():
        while not stopped.is_set():
            try:
                write_atomic(resps, HEARTBEAT, {"pid": os.getpid(), "time": time.time(),
                                                "state": "serving"})
            except OSError as e:
                log(f"heartbeat failed: {e}")
            stopped.wait(heartbeat_every)
    t = threading.Thread(target=beat, daemon=True)
    t.start()
    seen: set[str] = set()
    served = 0
    log(f"serving {io}")
    try:
        while max_requests is None or served < max_requests:
            names = sorted(n for n in os.listdir(reqs)
                           if n.endswith(".json") and ID_RE.fullmatch(n[:-5]) and n not in seen)
            if not names:
                time.sleep(poll)
                continue
            name = names[0]
            seen.add(name)
            rid = name[:-5]
            t0 = time.monotonic()
            kind = "?"
            try:
                raw = read_capped(reqs / name, MAX_REQUEST_BYTES)
                if raw is None:
                    raise ProtocolError("missing, not a regular file, or too large")
                req = check_request(json.loads(raw), rid)
                kind = req["kind"]
                resp = handle(req, handlers)
            except (ProtocolError, json.JSONDecodeError, UnicodeDecodeError) as e:
                resp = {"schema": RESPONSE_SCHEMA, "id": rid, "kind": kind, "status": "error",
                        "error": "invalid", "reason": str(e)[:MAX_REASON]}
            except Exception as e:          # never die on one request
                resp = {"schema": RESPONSE_SCHEMA, "id": rid, "kind": kind, "status": "error",
                        "error": "internal", "reason": f"{type(e).__name__}: {e}"[:MAX_REASON]}
            write_atomic(resps, name, resp)
            served += 1
            log(f"{rid} {kind}: {resp['status']}"
                + (f" ({resp.get('error')}: {resp.get('reason', '')[:300]})"
                   if resp["status"] != "ok" else "")
                + f" in {time.monotonic() - t0:.1f}s")
            if kind == "stop" and resp["status"] == "ok":
                break
    finally:
        stopped.set()
        t.join(timeout=heartbeat_every + 1)
        try:
            write_atomic(resps, HEARTBEAT, {"pid": os.getpid(), "time": time.time(),
                                            "state": "stopped"})
        except OSError:
            pass
        log(f"stopped after {served} requests")
    return served


def main_worker(io: Path, base: Path, core: Path, workdir: Path, timeout: float) -> int:
    uid = os.environ.get("SIGABA_LEAN_UID")
    lean_uid = int(uid) if uid else None
    if hasattr(os, "geteuid") and os.geteuid() == 0 and lean_uid is None:
        raise ProtocolError("as root, SIGABA_LEAN_UID must be set (Lean never runs as root)")
    return serve(io, Handlers(base, core, workdir, timeout), lean_uid=lean_uid)


# -- the host's side -------------------------------------------------------------------------------


class WorkerError(Exception):
    """A timeout, a dead worker or a malformed response: infrastructure, never an outcome."""


class Client:
    def __init__(self, io: Path, poll: float = 0.2, stale: float = HEARTBEAT_STALE,
                 clock: Callable[[], float] = time.monotonic):
        self.io, self.poll, self.stale, self.clock = Path(io), poll, stale, clock

    def new_id(self) -> str:
        return f"{time.time_ns():020d}{uuid.uuid4().hex[:16]}"

    def send(self, body: dict) -> str:
        rid = self.new_id()
        req = {"schema": REQUEST_SCHEMA, "id": rid, **body}
        check_request(req, rid)          # never send what the worker would refuse
        data = json.dumps(req, sort_keys=True)
        if len(data.encode()) > MAX_REQUEST_BYTES:
            raise ProtocolError("request too large")
        write_atomic(self.io / "requests", f"{rid}.json", req)
        return rid

    def alive(self) -> bool:
        p = self.io / "responses" / HEARTBEAT
        try:
            st = os.lstat(p)
        except OSError:
            return False
        if time.time() - st.st_mtime > self.stale:
            return False
        raw = read_capped(p, 4096)
        try:
            return json.loads(raw).get("state") == "serving"
        except (TypeError, ValueError, AttributeError):
            return False

    def wait(self, rid: str, kind: str, timeout: float) -> dict:
        p = self.io / "responses" / f"{rid}.json"
        t0 = self.clock()
        grace = min(self.stale, timeout)
        while True:
            if p.exists() or p.is_symlink():
                raw = read_capped(p, MAX_RESPONSE_BYTES)
                try:
                    resp = json.loads(raw) if raw is not None else None
                except (UnicodeDecodeError, json.JSONDecodeError):
                    resp = None
                if not isinstance(resp, dict) or resp.get("schema") != RESPONSE_SCHEMA or \
                        resp.get("id") != rid or resp.get("kind") != kind or \
                        resp.get("status") not in ("ok", "error"):
                    raise WorkerError("malformed response")
                return resp
            elapsed = self.clock() - t0
            if elapsed > timeout:
                raise WorkerError(f"no response within {timeout:.0f}s")
            if elapsed > grace and not self.alive():
                raise WorkerError("the worker is not alive (stale heartbeat)")
            time.sleep(self.poll)

    def call(self, body: dict, timeout: float) -> dict:
        return self.wait(self.send(body), body["kind"], timeout)

    def ping(self, timeout: float = CONTROL_WAIT) -> bool:
        r = self.call({"kind": "ping"}, timeout)
        return r["status"] == "ok"

    def stop(self, timeout: float = 60.0) -> bool:
        r = self.call({"kind": "stop"}, timeout)
        return r["status"] == "ok"


class ContainerSampler(EV.Sampler):
    """`Sampler` through the worker. Every failure is a `GenerationError` (the engine retries the
    same frozen seed, then records an infrastructure error; it never resamples)."""

    def __init__(self, io: Path, timeout: float = SAMPLE_WAIT, client: Client | None = None):
        self.client = client or Client(io)
        self.timeout = timeout

    def sample(self, gen: dict, level: int, seed: str) -> str:
        body = {"kind": "sample", "generator": {k: gen[k] for k in sorted(GEN_KEYS)},
                "level": level, "seed": seed}
        try:
            r = self.client.call(body, self.timeout)
        except (WorkerError, ProtocolError, OSError) as e:
            raise EV.GenerationError(f"lean worker: {e}") from None
        if r["status"] == "ok":
            bits = r.get("descriptor_bits")
            if set(r) != {"schema", "id", "kind", "status", "descriptor_bits"} or \
                    not isinstance(bits, str) or not re.fullmatch(r"[01]*", bits):
                raise EV.GenerationError("lean worker: malformed response")
            return bits
        reason = r.get("reason") if isinstance(r.get("reason"), str) else ""
        raise EV.GenerationError(f"lean worker ({str(r.get('error'))[:20]}): {reason[:500]}")


class ContainerVerifier(EV.Verifier):
    """`Verifier` through the worker. A timeout, a dead worker, a refused request or a malformed
    response is the verdict `error` (infrastructure), never `accepted` or `rejected`."""

    ERROR = {"verdict": "error", "theorem_sha256": None, "certified_value": None}
    REJECTED = {"verdict": "rejected", "theorem_sha256": None, "certified_value": None}

    def __init__(self, io: Path, slack: float = VERIFY_SLACK, client: Client | None = None):
        self.client = client or Client(io)
        self.slack = slack

    def verify(self, req, solution: dict) -> dict:
        text, theorem = solution.get("module_text"), solution.get("theorem")
        # The solver's answer, not the infrastructure: what LeanTaskVerifier rejects up front.
        if not isinstance(text, str) or not isinstance(theorem, str) or \
                len(text.encode("utf-8", "surrogatepass")) > MAX_MODULE_BYTES or \
                len(theorem) > MAX_THEOREM:
            return dict(self.REJECTED)
        lean_seconds = int(req.profile.get("budget", {}).get("lean_seconds", 0) or 0)
        if lean_seconds < 1:
            return dict(self.ERROR)
        body = {"kind": "verify", "solution": {"module_text": text, "theorem": theorem},
                "request": {"role": req.role, "family_id": req.family_id,
                            "lean_family": req.lean_family, "lean_module": req.lean_module,
                            "descriptor_bits": req.descriptor_bits, "target": req.target,
                            "notebook_sha256": req.notebook_sha256,
                            "lean_seconds": min(lean_seconds, 86400)}}
        try:
            r = self.client.call(body, lean_seconds + self.slack)
        except (WorkerError, ProtocolError, OSError):
            return dict(self.ERROR)
        if r["status"] != "ok" or set(r) != {"schema", "id", "kind", "status", "result"}:
            return dict(self.ERROR)
        try:
            return check_verify_result(r["result"])
        except ProtocolError:
            return dict(self.ERROR)


# -- the container ---------------------------------------------------------------------------------


def docker_argv(image: str, base: Path, io: Path, name: str, timeout: float = SAMPLE_STEP_SECONDS,
                memory: str = "12g", cpus: str = "4") -> list[str]:
    """`docker run -d` of the worker. Only fixed variables are passed (`-e NAME=value`); no
    `--env-file`, no host variable by name, so no token can reach the container."""
    if not re.fullmatch(r"[\w./:-]+@sha256:[0-9a-f]{64}", image):
        raise ProtocolError("pin the image by digest")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,62}", name):
        raise ProtocolError("bad container name")
    if not re.fullmatch(r"[0-9]+[gm]", memory) or not re.fullmatch(r"[0-9]+(\.[0-9]+)?", cpus):
        raise ProtocolError("bad resource limits")
    base, io = Path(base).resolve(), Path(io).resolve()
    for p in (base, io):
        if "," in str(p) or ":" in str(p):
            raise ProtocolError(f"unsupported path {p}")
    return ["docker", "run", "-d", "--name", name, *CONTAINER_FLAGS,
            "--memory", memory, "--cpus", cpus, "--pids-limit", "4096",
            "-v", f"{base}:/base:ro", "-v", f"{io}:/io", "-w", "/base",
            "--entrypoint", "python3", image, "-m", "ci.learning.cli", "lean-worker",
            "--io", "/io", "--base", "/base", "--core", "/core", "--workdir", "/work/lean",
            "--timeout", str(int(timeout))]
