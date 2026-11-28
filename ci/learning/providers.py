"""Model providers for the trusted evaluator (spec 8.1, 8.3-8.4).

`local-cli` runs one solver program per trial. The programs live in `ci/learning/solvers/`: base
branch code, chosen by name in the maintainers' policy (`profiles[].settings.solver`), never an
arbitrary path. Each trial gets a fresh empty directory, a scrubbed environment and the profile's
wall-clock limit. The program reads one request on standard input:

    {"schema": "sigaba.learning.solver-request.v1", "role", "notebook" (text), "notebook_sha256",
     "family": {"id", "lean_family", "lean_module"}, "descriptor_bits", "target" (the statement to
     prove, `SigabaNeo.Benchmark.Target <family> <bits as a Lean list>`), "budget"}

and writes one response on standard output:

    {"status": "answered" | "no_answer" | "budget_exhausted" | "timeout" | "provider_error",
     "solution": {"module_text": "<a Lean module>", "theorem": "<its theorem's full name>"} | null,
     "usage": {"model_calls", "input_tokens", "output_tokens", ..., "wall_seconds"},
     "model": "<the model the provider reported>"}

Nothing the program says is a score: the verifier (`#sigaba_task_check` in the sandbox) decides.

A trial runs only when the runner's environment says the evaluation is authorized
(`SIGABA_LEARNING_EVALUATOR=authorized`, set by maintainers in the protected `learning-evaluator`
Environment or on their own machine). This prevents an accidental paid run; without it the
provider is not authorized and the evaluator answers `awaiting_evaluator`. Never a fallback:
an unknown solver name, a missing program or a missing model CLI is `provider_error`.

Solvers:

* `scripted-fixture`: a deterministic program for the bootstrap fixture families. It answers
  only when the notebook names the right lemma, so a paired comparison between two notebooks gives
  a real, Lean-verified difference without any model. A pipeline test, not research.
* `claude-code`: runs the Claude Code CLI (`claude -p`) with the notebook and the task, and
  extracts the Lean module from its answer. Opt-in and metered by the provider: a maintainer
  enables it, with a budget.
* `codex`: the same with the Codex CLI (`codex exec --json`), read-only sandbox, its tools
  disabled.

A profile names one solver (`settings.solver`) or several (`settings.solvers`, comma-separated,
e.g. `"claude-code,codex"`): task i of a contract goes to `solvers[i mod len]`, the same
assignment for every arm (`evaluate.solver_for`); `SolverRequest.solver` carries it here.

Credentials (subscriptions, never printed, never given to Lean):

* Claude Code: `CLAUDE_CODE_OAUTH_TOKEN` (`claude setup-token`; `ANTHROPIC_API_KEY` is accepted
  for local use) passes through the environment to the solver program only.
* Codex: a ChatGPT login's `auth.json`. The runner writes it once to a private file and names it
  in `SIGABA_CODEX_AUTH_FILE`; each codex trial copies it into its fresh HOME
  (`$HOME/.codex/auth.json`, mode 0600) and deletes that HOME afterwards. The JSON itself is never
  in any environment. A token the CLI refreshes during a trial is copied back to that file, so
  later trials of the same run use it (the repository secret itself cannot be updated).

When a credential is present the solver gets a fresh temporary HOME (no login state is needed or
kept). A missing credential, an expired login or a subscription rate limit is the solver's
`provider_error` (an infrastructure error: retried, then the run stops), never `no_answer`;
`PROVIDER_ERRORS` counts them per solver and kind for the cycle's summary.
"""

from __future__ import annotations

import json
import re
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

AUTH_ENV = "SIGABA_LEARNING_EVALUATOR"
SOLVERS_DIR = Path(__file__).resolve().parent / "solvers"
SOLVERS = {"scripted-fixture": "scripted_fixture.py", "claude-code": "claude_code.py",
           "codex": "codex.py"}
# Environment variables a solver may see (the model CLI's own login lives in HOME on the
# maintainer's machine; a hosted runner passes its token through the Environment).
PASS_ENV = ("PATH", "LANG", "LC_ALL", "ANTHROPIC_API_KEY", "CLAUDE_CODE_OAUTH_TOKEN")
TOKEN_ENV = ("ANTHROPIC_API_KEY", "CLAUDE_CODE_OAUTH_TOKEN")
CODEX_AUTH_ENV = "SIGABA_CODEX_AUTH_FILE"
MAX_AUTH_BYTES = 64 * 1024
MAX_OUTPUT = 4 * 1024 * 1024
ERROR_KINDS = ("auth", "rate_limit", "cli_missing", "protocol", "other")
# provider errors so far in this process: {solver: {kind: count}} (no secret in it)
PROVIDER_ERRORS: dict[str, dict[str, int]] = {}


_SECRETISH = re.compile(r"[A-Za-z0-9_\-+/=.]{24,}")


def redact(text) -> str:
    """A short, secret-free excerpt of a CLI's error message for the run log: any long
    token-like run of characters is replaced, and at most 300 characters are kept."""
    return _SECRETISH.sub("[redacted]", " ".join(str(text or "").split()))[:300]


def note_error(solver: str | None, kind, detail=None) -> None:
    if detail:
        print(f"provider error ({solver}, {kind}): {redact(detail)}", file=sys.stderr)
    kind = kind if kind in ERROR_KINDS else "other"
    d = PROVIDER_ERRORS.setdefault(str(solver), {})
    d[kind] = d.get(kind, 0) + 1


def solvers_of(profile: dict) -> list[str]:
    from .policy import solvers
    return solvers(profile)


def lean_list(bits: str) -> str:
    return "[" + ", ".join("true" if c == "1" else "false" for c in bits) + "]"


class LocalCliProvider:
    name = "local-cli"

    def __init__(self, env: dict | None = None, home: Path | None = None):
        self.env = os.environ if env is None else env
        self.home = home

    def authorized(self, profile: dict) -> bool:
        names = solvers_of(profile)
        return (profile.get("provider") == self.name and self.env.get(AUTH_ENV) == "authorized"
                and bool(names) and all(n in SOLVERS for n in names)
                and len(set(names)) == len(names))

    def request(self, req) -> dict:
        return {"schema": "sigaba.learning.solver-request.v1", "role": req.role,
                "notebook": req.notebook.decode("utf-8", "replace"),
                "notebook_sha256": req.notebook_sha256,
                "family": {"id": req.family_id, "lean_family": req.lean_family,
                           "lean_module": req.lean_module},
                "descriptor_bits": req.descriptor_bits,
                "target": f"SigabaNeo.Benchmark.Target {req.lean_family} "
                          f"{lean_list(req.descriptor_bits)}",
                "budget": req.profile.get("budget", {})}

    def solve(self, req):
        from .evaluate import SolverResponse
        s = req.profile.get("settings", {})
        names = solvers_of(req.profile)
        name = getattr(req, "solver", None) or (names[0] if names else None)
        prog = SOLVERS.get(name) if name in names else None
        if prog is None or not (SOLVERS_DIR / prog).is_file():
            note_error(name, "protocol")
            return SolverResponse("provider_error", None, {}, None)
        wall = int(req.profile.get("budget", {}).get("wall_seconds", 600))
        work = Path(tempfile.mkdtemp(prefix="solver-"))
        home = None
        env = {k: v for k, v in self.env.items() if k in PASS_ENV}
        if name != "claude-code":           # a credential goes only to its own CLI
            for k in TOKEN_ENV:
                env.pop(k, None)
        auth = self.env.get(CODEX_AUTH_ENV) if name == "codex" else None
        try:
            if auth or (self.home is None and any(env.get(k) for k in TOKEN_ENV)):
                # A credential is given: a fresh HOME, so no login state is read or kept.
                home = Path(tempfile.mkdtemp(prefix="solver-home-"))
                env["HOME"] = str(home)
            elif self.home:
                env["HOME"] = str(self.home)
            else:
                env["HOME"] = self.env.get("HOME", str(work))
            if auth:
                if not install_codex_auth(Path(auth), home):
                    note_error(name, "auth")
                    return SolverResponse("provider_error", None, {}, None)
            env["SIGABA_SOLVER_SETTINGS"] = json.dumps(s, sort_keys=True)
            t0 = time.monotonic()
            try:
                p = subprocess.run([sys.executable, "-I", str(SOLVERS_DIR / prog)], cwd=work,
                                   start_new_session=True,
                                   env=env, input=json.dumps(self.request(req)), text=True,
                                   capture_output=True, timeout=wall)
            except subprocess.TimeoutExpired:
                return SolverResponse("timeout", None, {"model_calls": None,
                                                        "wall_seconds": wall}, None)
            if auth:
                save_codex_auth(home, Path(auth))
        finally:
            shutil.rmtree(work, ignore_errors=True)
            if home is not None:
                shutil.rmtree(home, ignore_errors=True)
        elapsed = int(time.monotonic() - t0)
        if p.returncode != 0 or len(p.stdout) > MAX_OUTPUT:
            note_error(name, "protocol")
            return SolverResponse("provider_error", None, {"wall_seconds": elapsed}, None)
        try:
            out = json.loads(p.stdout)
        except json.JSONDecodeError:
            out = None
        if not isinstance(out, dict):
            note_error(name, "protocol")
            return SolverResponse("provider_error", None, {"wall_seconds": elapsed}, None)
        usage = out.get("usage") if isinstance(out.get("usage"), dict) else {}
        usage = {**usage, "wall_seconds": elapsed}   # measured here, not reported
        sol = out.get("solution")
        if not (isinstance(sol, dict) and isinstance(sol.get("module_text"), str) and
                isinstance(sol.get("theorem"), str)):
            sol = None
        status = out.get("status")
        if status not in ("answered", "no_answer", "budget_exhausted", "timeout",
                          "provider_error"):
            status = "provider_error"
        if status == "provider_error":
            note_error(name, out.get("error"), out.get("detail"))
        model = out.get("model") if isinstance(out.get("model"), str) else None
        return SolverResponse(status, sol, usage, model)


def install_codex_auth(src: Path, home: Path | None) -> bool:
    """Copy the runner's private Codex login into the trial's fresh HOME (`.codex/auth.json`,
    mode 0600). False when it is missing, too large or not a JSON object (an expired or absent
    login: the trial is a provider error)."""
    if home is None:
        return False
    try:
        data = src.read_bytes()
        if len(data) > MAX_AUTH_BYTES or not isinstance(json.loads(data), dict):
            return False
    except (OSError, ValueError):
        return False
    d = home / ".codex"
    d.mkdir(mode=0o700, exist_ok=True)
    os.chmod(d, 0o700)
    fd = os.open(d / "auth.json", os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(data)
    os.chmod(d / "auth.json", 0o600)
    return True


def save_codex_auth(home: Path | None, dst: Path) -> None:
    """A token the CLI refreshed during the trial goes back to the runner's private file (only a
    JSON object of bounded size, written with mode 0600 and renamed)."""
    if home is None:
        return
    p = home / ".codex" / "auth.json"
    try:
        if p.is_symlink():
            return
        data = p.read_bytes()
        if len(data) > MAX_AUTH_BYTES or not isinstance(json.loads(data), dict):
            return
        if data == dst.read_bytes():
            return
        tmp = dst.with_name(dst.name + ".tmp")
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        os.replace(tmp, dst)
    except (OSError, ValueError):
        pass
