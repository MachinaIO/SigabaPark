"""A solver that asks the Codex CLI (ci/learning/providers.py, solver `codex`).

Opt-in and metered like `claude-code`: it runs only when a maintainer's policy profile names it
and the runner is authorized. The prompt is `claude_code.py`'s (the notebook as data, the exact
Lean statement, one Lean module in a ```lean block as the answer).

The CLI runs as `codex exec --json` in the trial's empty directory with a read-only sandbox, no
user configuration or rules, an ephemeral session, web search off and its tools disabled (shell,
unified exec, apps/MCP, plugins, memories, browser, computer use, images): the model answers from
the prompt. Flags checked against Codex CLI 0.169.0 (`codex exec --help`, `codex features list`).

Credentials: a ChatGPT login's `auth.json` in `$HOME/.codex/` (the provider copies the runner's
private copy into the trial's fresh HOME), or the CLI's own login on a maintainer's machine.

Output (`--json`, one event per line): `item.completed` with an `agent_message` item holds the
answer; `turn.completed` holds `usage` (`input_tokens`, `cached_input_tokens`, `output_tokens`);
`turn.failed` / `error` hold `message`. A failed turn without an answer is the service's failure
(an expired or missing login, a subscription usage or rate limit, a network or API error), so it
is `provider_error` (`error` = `auth` | `rate_limit` | `other`), never `no_answer`: the trial is an
infrastructure error. The events carry no model name: `model` is the profile's `model` setting
(prefixed `codex:`), or `codex:default`.

Settings (`profiles[].settings`): `model` (optional), `effort` (optional:
`model_reasoning_effort`).
"""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from claude_code import PROMPT  # noqa: E402  (the same prompt for both models)

DISABLED = ("shell_tool", "unified_exec", "apps", "plugins", "remote_plugin", "memories",
            "browser_use", "browser_use_external", "computer_use", "in_app_browser",
            "image_generation", "view_image", "skill_search", "tool_suggest", "multi_agent",
            "sleep_tool")
RATE_LIMIT = re.compile(r"rate.?limit|usage limit|usage_limit|limit reached|try again (in|at)|"
                        r"too many requests|\b429\b|quota", re.I)
AUTH = re.compile(r"log ?out|log ?in|sign(ed)? ?in|refresh(ed)? token|access token|"
                  r"unauthori[sz]ed|\b401\b|\b403\b|authenticat|credential|auth\.json", re.I)


def classify(messages: list[str]) -> str:
    text = " | ".join(messages)[:8000]
    if RATE_LIMIT.search(text):
        return "rate_limit"
    if AUTH.search(text):
        return "auth"
    return "other"


def emit(obj: dict) -> int:
    print(json.dumps(obj))
    return 0


def main() -> int:
    req = json.loads(sys.stdin.read())
    s = json.loads(os.environ.get("SIGABA_SOLVER_SETTINGS", "{}"))
    exe = shutil.which("codex")
    if exe is None:
        return emit({"status": "provider_error", "error": "cli_missing", "solution": None,
                     "usage": {}})
    fam = req["family"]
    prompt = PROMPT.format(target=req["target"], module=fam["lean_module"],
                           target_short=req["target"], notebook=req["notebook"])
    argv = [exe, "exec", "--json", "--skip-git-repo-check", "--ephemeral",
            "--ignore-user-config", "--ignore-rules", "--sandbox", "read-only",
            "--color", "never", "-c", 'web_search="disabled"']
    for f in DISABLED:
        argv += ["--disable", f]
    if s.get("model"):
        argv += ["--model", str(s["model"])]
    if s.get("effort"):
        argv += ["-c", f'model_reasoning_effort="{re.sub(r"[^a-z]", "", str(s["effort"]))}"']
    argv.append(prompt)
    model = ("codex:" + str(s["model"]))[:256] if s.get("model") else "codex:default"
    # Standard input must not be inherited: the CLI would read the prompt from it.
    try:
        p = subprocess.run(argv, capture_output=True, text=True, stdin=subprocess.DEVNULL,
                           timeout=float(req.get("budget", {}).get("wall_seconds", 600)))
    except subprocess.TimeoutExpired:
        return emit({"status": "timeout", "solution": None, "usage": {"model_calls": 1},
                     "model": model})
    answer, errors, turns = None, [], 0
    usage = {"input_tokens": 0, "output_tokens": 0, "cached_tokens": 0}
    seen_usage = False
    for line in (p.stdout or "").splitlines():
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(ev, dict):
            continue
        t = ev.get("type")
        if t == "item.completed" and isinstance(ev.get("item"), dict):
            it = ev["item"]
            if it.get("type") == "agent_message" and isinstance(it.get("text"), str):
                answer = it["text"]
        elif t == "turn.completed":
            turns += 1
            u = ev.get("usage") if isinstance(ev.get("usage"), dict) else {}
            for k, src in (("input_tokens", "input_tokens"), ("output_tokens", "output_tokens"),
                           ("cached_tokens", "cached_input_tokens")):
                v = u.get(src)
                if isinstance(v, int) and not isinstance(v, bool) and v >= 0:
                    usage[k] += v
                    seen_usage = True
        elif t == "turn.failed":
            e = ev.get("error")
            errors.append(str(e.get("message") if isinstance(e, dict) else e))
        elif t == "error":
            errors.append(str(ev.get("message")))
    usage = {**(usage if seen_usage else {}), "model_calls": max(1, turns)}
    m = re.search(r"```lean\s*\n(.*?)```", answer or "", re.S)
    if m is None:
        if answer is None and (errors or p.returncode != 0 or turns == 0):
            return emit({"status": "provider_error",
                         "error": classify(errors + [p.stderr or ""]), "solution": None,
                         "usage": usage, "model": model,
                         "detail": (" | ".join(errors) + " " + (p.stderr or ""))[-600:]})
        return emit({"status": "no_answer", "solution": None, "usage": usage, "model": model})
    return emit({"status": "answered", "usage": usage, "model": model,
                 "solution": {"module_text": m.group(1), "theorem": "Answers.Solution.solve"}})


if __name__ == "__main__":
    sys.exit(main())
