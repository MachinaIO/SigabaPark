"""Several solvers per profile (task i -> solvers[i mod len], the same for every arm), the
per-solver breakdown, the Codex solver against a fake `codex`, subscription credentials (the
Codex login copied into a fresh HOME with mode 0600 and removed; tokens only for their own CLI),
and service failures (missing or expired login, rate limits) as provider errors, never as
unsolved. No model is called."""

from __future__ import annotations

import json
import os
import stat
import sys
from pathlib import Path

from ci.learning import contract as C, evaluate as EV, providers as P, schema
from ci.learning.tests.helpers import TempCase
from ci.learning.tests.test_cycle import CycleCase, bad, good
from ci.learning.tests.test_evaluate import usage

DESIGN = "SigabaNeo.Benchmark.Fixture.avoidDesignFamily"
AUTH_JSON = '{"tokens": {"access_token": "AT-very-secret", "refresh_token": "RT-secret"}}'


def req(solver: str, solvers: str | None = None, wall=60):
    settings = {"solvers": solvers} if solvers else {"solver": solver}
    profile = {"profile_id": "p", "role": "design", "provider": "local-cli", "model": "m",
               "settings": settings, "budget": {"wall_seconds": wall}}
    return EV.SolverRequest("design", profile, b"notebook", "0" * 64, "avoid-word", DESIGN,
                            "SigabaNeoStd.Benchmarks.Families.AvoidWordDesign", "0110",
                            "target", solver)


class Mix(CycleCase):
    def setUp(self):
        super().setUp()
        self.pol["profiles"][0]["settings"] = {"solvers": "model-a,model-b,model-c"}
        self.set_policy(self.pol)
        self.seen = []

        def behave(r):
            self.seen.append((r.notebook, r.descriptor_bits, r.solver))
            # model-b never solves; the others solve with a GOOD notebook
            if r.notebook.startswith(b"GOOD") and r.solver != "model-b":
                return EV.SolverResponse("answered", {"module_text": "proof", "theorem": "t"},
                                         usage(), r.solver)
            return EV.SolverResponse("no_answer", None, usage(), r.solver)
        self.provider = EV.MockProvider(behave)

    def test_assignment_fixed_and_shared_by_arms(self):
        res = self.cycle([self.candidate(good(1)), self.candidate(bad(2))])
        con = self.kinds(res, "contract")[0]
        self.assertEqual(con["solvers"], ["model-a", "model-b", "model-c"])
        trials = self.kinds(res, "trial")
        for t in trials:
            self.assertEqual(t["solver"], ["model-a", "model-b", "model-c"][t["pair_id"] % 3])
            self.assertEqual(schema.check_record(t), [])
        by_task = {}
        for t in trials:
            by_task.setdefault(t["pair_id"], set()).add(t["solver"])
        self.assertTrue(all(len(v) == 1 for v in by_task.values()))   # every arm, same solver
        # deterministic: a contract with the same profile assigns the same way
        self.assertEqual([EV.solver_for(con, i) for i in range(7)],
                         ["model-a", "model-b", "model-c"] * 2 + ["model-a"])

    def test_by_solver_sums_to_pooled(self):
        res = self.cycle([self.candidate(good(1)), self.candidate(bad(2))])
        for comp in self.kinds(res, "comparison"):
            self.assertEqual(schema.check_record(comp), [])
            split = comp["by_solver"]
            self.assertEqual(sorted(split), ["model-a", "model-b", "model-c"])
            for k in ("n", "w", "l", "incumbent_successes", "candidate_successes"):
                self.assertEqual(sum(v[k] for v in split.values()), comp[k], k)
            self.assertEqual(split["model-b"]["candidate_successes"], 0)
        win = [c for c in self.kinds(res, "comparison") if c["pr"] == 1][0]
        self.assertEqual(win["by_solver"]["model-a"]["w"], win["by_solver"]["model-a"]["n"])

    def test_report_shows_the_breakdown(self):
        import io
        from contextlib import redirect_stdout
        from ci.learning import report
        self.cycle([self.candidate(good(1))])
        out = self.tmp / "report"
        with redirect_stdout(io.StringIO()):
            report.main(["--records", str(self.tmp / "records"), "--out", str(out),
                         "--policy", str(self.base / "meta" / "learning.json"),
                         "--base", str(self.base)])
        html = (out / "index.html").read_text()
        self.assertIn("By solver", html)
        self.assertIn("model-b: n=3 old 0 new 0", html)
        self.assertIn("model-b: n=3", (out / "comparisons.csv").read_text())

    def test_profile_without_solvers_has_no_assignment(self):
        self.pol["profiles"][0]["settings"] = {}
        res = self.cycle([self.candidate(good(1))])
        self.assertNotIn("solvers", self.kinds(res, "contract")[0])
        self.assertTrue(all(t["solver"] is None for t in self.kinds(res, "trial")))
        self.assertNotIn("by_solver", self.kinds(res, "comparison")[0])

    def test_duplicate_solvers_refused(self):
        p = dict(self.pol["profiles"][0], settings={"solvers": "a,a"})
        with self.assertRaises(ValueError):
            C.build(stage="cycle", role="design", scope="fresh_seed", provisional=True,
                    arms=[], mixture=[], excluded_families=[], trials_planned=1, profile=p,
                    pol=self.pol, calibration_snapshot=[],
                    cycle={"cycle_id": "cycle-" + "0" * 32, "tasks": 1, "candidates": 0,
                           "bonferroni_m": 1, "curriculum": "exploration"})
        self.assertFalse(P.LocalCliProvider(env={P.AUTH_ENV: "authorized"}).authorized(
            dict(p, provider="local-cli")))

    def test_provider_error_is_infra_and_counted(self):
        def behave(r):
            if r.solver == "model-b":
                return EV.SolverResponse("provider_error", None, {"wall_seconds": 1}, None)
            return EV.SolverResponse("no_answer", None, usage(), r.solver)
        res = self.cycle([self.candidate(good(1))], provider=EV.MockProvider(behave))
        trials = self.kinds(res, "trial")
        b = [t for t in trials if t["solver"] == "model-b"]
        self.assertTrue(b and all((t["outcome"], t["reason"]) == ("infra_error", "provider_error")
                                  for t in b))
        self.assertFalse(any(t["outcome"] == "unsolved" and t["solver"] == "model-b"
                             for t in trials))
        self.assertEqual(res["provider_errors"], {"model-b": len(b)})
        self.assertEqual(res["roles"]["design"]["status"], "infra_error")


class FakeCli(TempCase):
    """Fake `codex` / `claude` executables on PATH. Each records its environment, HOME listing and
    auth file mode into `self.tmp/seen-<name>.json`, then prints the configured output."""

    def fake(self, name: str, stdout: str, rc: int = 0):
        bindir = self.tmp / "bin"
        bindir.mkdir(exist_ok=True)
        seen = self.tmp / f"seen-{name}.json"
        out = self.tmp / f"out-{name}.txt"
        out.write_text(stdout)
        script = f"""#!{sys.executable}
import json, os, stat, sys
home = os.environ.get("HOME", "")
auth = os.path.join(home, ".codex", "auth.json")
info = {{"env": dict(os.environ), "argv": sys.argv[1:], "home": home,
        "auth": open(auth).read() if os.path.exists(auth) else None,
        "auth_mode": stat.S_IMODE(os.stat(auth).st_mode) if os.path.exists(auth) else None,
        "codex_dir_mode": stat.S_IMODE(os.stat(os.path.dirname(auth)).st_mode)
                          if os.path.exists(auth) else None}}
open({str(seen)!r}, "w").write(json.dumps(info))
sys.stdout.write(open({str(out)!r}).read())
sys.exit({rc})
"""
        p = bindir / name
        p.write_text(script)
        p.chmod(0o755)
        return seen

    def provider(self, **env):
        return P.LocalCliProvider(env={"PATH": f"{self.tmp / 'bin'}:/usr/bin:/bin",
                                       P.AUTH_ENV: "authorized", **env})

    def setUp(self):
        super().setUp()
        P.PROVIDER_ERRORS.clear()


def codex_events(*events) -> str:
    return "".join(json.dumps(e) + "\n" for e in events)


ANSWER = "Here:\n```lean\nimport X\n\ntheorem solve : True := trivial\n```\n"


class Codex(FakeCli):
    def test_parses_answer_and_usage(self):
        self.fake("codex", codex_events(
            {"type": "thread.started", "thread_id": "t"}, {"type": "turn.started"},
            {"type": "item.completed", "item": {"id": "i", "type": "agent_message",
                                                "text": ANSWER}},
            {"type": "turn.completed", "usage": {"input_tokens": 120, "cached_input_tokens": 20,
                                                 "output_tokens": 30}}))
        r = self.provider().solve(req("codex"))
        self.assertEqual(r.status, "answered")
        self.assertIn("theorem solve : True", r.solution["module_text"])
        self.assertEqual(r.solution["theorem"], "Answers.Solution.solve")
        self.assertEqual((r.usage["input_tokens"], r.usage["output_tokens"],
                          r.usage["cached_tokens"], r.usage["model_calls"]), (120, 30, 20, 1))
        self.assertEqual(r.model_reported, "codex:default")
        argv = json.loads((self.tmp / "seen-codex.json").read_text())["argv"]
        self.assertEqual(argv[:2], ["exec", "--json"])
        for f in ("--ephemeral", "--ignore-user-config", "--skip-git-repo-check"):
            self.assertIn(f, argv)
        self.assertEqual(argv[argv.index("--sandbox") + 1], "read-only")
        disabled = [argv[i + 1] for i, x in enumerate(argv) if x == "--disable"]
        self.assertIn("shell_tool", disabled)
        self.assertIn("apps", disabled)
        self.assertIn("SigabaNeo.Benchmark.Target", argv[-1])

    def test_no_lean_block_is_no_answer(self):
        self.fake("codex", codex_events(
            {"type": "item.completed", "item": {"type": "agent_message", "text": "I can't."}},
            {"type": "turn.completed", "usage": {"input_tokens": 1, "output_tokens": 1}}))
        self.assertEqual(self.provider().solve(req("codex")).status, "no_answer")

    def test_auth_and_rate_limit_are_provider_errors(self):
        cases = {
            "auth": "Your access token could not be refreshed. Please log out and sign in again.",
            "rate_limit": "You've hit your usage limit. Upgrade or try again in 3 hours.",
            "other": "stream disconnected before completion",
        }
        for kind, msg in cases.items():
            P.PROVIDER_ERRORS.clear()
            self.fake("codex", codex_events({"type": "turn.started"},
                                            {"type": "error", "message": msg},
                                            {"type": "turn.failed", "error": {"message": msg}}),
                      rc=1)
            r = self.provider().solve(req("codex"))
            self.assertEqual(r.status, "provider_error", kind)
            self.assertEqual(P.PROVIDER_ERRORS, {"codex": {kind: 1}})

    def test_missing_cli_is_provider_error(self):
        p = P.LocalCliProvider(env={"PATH": "/nonexistent", P.AUTH_ENV: "authorized"})
        self.assertEqual(p.solve(req("codex")).status, "provider_error")
        self.assertEqual(P.PROVIDER_ERRORS, {"codex": {"cli_missing": 1}})

    def test_auth_file_copied_0600_then_removed(self):
        auth = self.tmp / "private" / "codex-auth.json"
        auth.parent.mkdir(mode=0o700)
        auth.write_text(AUTH_JSON)
        seen = self.fake("codex", codex_events(
            {"type": "item.completed", "item": {"type": "agent_message", "text": ANSWER}},
            {"type": "turn.completed", "usage": {}}))
        r = self.provider(**{P.CODEX_AUTH_ENV: str(auth), "HOME": str(self.tmp),
                             "CLAUDE_CODE_OAUTH_TOKEN": "sk-ant-oat01-claude-secret"}
                          ).solve(req("codex"))
        self.assertEqual(r.status, "answered")
        info = json.loads(seen.read_text())
        self.assertEqual(info["auth"], AUTH_JSON)
        self.assertEqual(info["auth_mode"], 0o600)
        self.assertEqual(info["codex_dir_mode"], 0o700)
        self.assertNotEqual(info["home"], str(self.tmp))          # a fresh HOME
        self.assertFalse(Path(info["home"]).exists())               # removed afterwards
        env_text = json.dumps(info["env"])
        for secret in ("AT-very-secret", "RT-secret", "claude-secret", "codex-auth.json"):
            self.assertNotIn(secret, env_text)
        self.assertNotIn(P.CODEX_AUTH_ENV, info["env"])
        self.assertEqual(auth.read_text(), AUTH_JSON)               # unchanged

    def test_refreshed_login_is_kept_for_the_next_trial(self):
        auth = self.tmp / "auth.json"
        auth.write_text(AUTH_JSON)
        os.chmod(auth, 0o600)
        bindir = self.tmp / "bin"
        bindir.mkdir()
        (bindir / "codex").write_text(f"""#!{sys.executable}
import json, os
p = os.path.join(os.environ["HOME"], ".codex", "auth.json")
d = json.load(open(p)); d["tokens"]["access_token"] = "AT-refreshed"
open(p, "w").write(json.dumps(d))
print(json.dumps({{"type": "turn.completed", "usage": {{}}}}))
""")
        (bindir / "codex").chmod(0o755)
        self.provider(**{P.CODEX_AUTH_ENV: str(auth)}).solve(req("codex"))
        self.assertIn("AT-refreshed", auth.read_text())
        self.assertEqual(stat.S_IMODE(os.stat(auth).st_mode), 0o600)

    def test_missing_auth_file_is_provider_error(self):
        self.fake("codex", codex_events({"type": "turn.completed", "usage": {}}))
        r = self.provider(**{P.CODEX_AUTH_ENV: str(self.tmp / "absent.json")}).solve(req("codex"))
        self.assertEqual(r.status, "provider_error")
        self.assertEqual(P.PROVIDER_ERRORS, {"codex": {"auth": 1}})
        self.assertFalse((self.tmp / "seen-codex.json").exists())   # the CLI never ran


class Claude(FakeCli):
    def claude_out(self, **kw):
        out = {"type": "result", "is_error": False, "subtype": "success", "num_turns": 1,
               "result": ANSWER, "usage": {"input_tokens": 5, "output_tokens": 7},
               "modelUsage": {"claude-x": {}}}
        out.update(kw)
        return json.dumps(out)

    def test_token_only_for_claude_and_fresh_home(self):
        seen = self.fake("claude", self.claude_out())
        auth = self.tmp / "auth.json"
        auth.write_text(AUTH_JSON)
        r = self.provider(CLAUDE_CODE_OAUTH_TOKEN="sk-ant-oat01-tok", HOME=str(self.tmp),
                          **{P.CODEX_AUTH_ENV: str(auth)}).solve(req("claude-code"))
        self.assertEqual(r.status, "answered")
        info = json.loads(seen.read_text())
        self.assertEqual(info["env"]["CLAUDE_CODE_OAUTH_TOKEN"], "sk-ant-oat01-tok")
        self.assertNotEqual(info["home"], str(self.tmp))
        self.assertFalse(Path(info["home"]).exists())
        self.assertIsNone(info["auth"])                   # the Codex login is not given
        self.assertNotIn("AT-very-secret", json.dumps(info["env"]))
        self.assertNotIn("--bare", info["argv"])

    def test_service_failures_are_provider_errors(self):
        cases = {
            "auth": dict(is_error=True, result="Not logged in · Please run /login",
                         terminal_reason="api_error", modelUsage={}),
            "auth2": dict(is_error=True, terminal_reason="api_error", modelUsage={},
                          result="Failed to authenticate. API Error: 401 OAuth access token "
                                 "is invalid."),
            "rate_limit": dict(is_error=True, modelUsage={},
                               result="Claude AI usage limit reached|1767225600"),
            "other": dict(is_error=True, terminal_reason="api_error", modelUsage={},
                          result="API Error: 500 Internal server error"),
        }
        for kind, kw in cases.items():
            P.PROVIDER_ERRORS.clear()
            self.fake("claude", self.claude_out(**kw), rc=1 if kind != "rate_limit" else 0)
            r = self.provider(CLAUDE_CODE_OAUTH_TOKEN="t").solve(req("claude-code"))
            self.assertEqual(r.status, "provider_error", kind)
            self.assertEqual(list(P.PROVIDER_ERRORS["claude-code"]), [kind.rstrip("2")])

    def test_budget_stop_is_the_models(self):
        self.fake("claude", self.claude_out(is_error=True, subtype="error_max_budget_usd",
                                            result=""))
        self.assertEqual(self.provider().solve(req("claude-code")).status, "budget_exhausted")

    def test_missing_credential_gives_infra_not_unsolved(self):
        """No token and no login in HOME: the CLI says `Not logged in`; the engine records an
        infrastructure error, never `unsolved`."""
        self.fake("claude", self.claude_out(is_error=True, modelUsage={},
                                            terminal_reason="api_error",
                                            result="Not logged in · Please run /login"))
        prov = self.provider(HOME=str(self.tmp))
        eng = EV.Engine(None, {"promotion": {"infra_retries": 1},
                               "epoch": {"core_revision": "c" * 40, "dag_snapshot": "d" * 40,
                                         "environment_id": "env-2"}},
                        prov, None, None)
        out = eng._attempt(req("claude-code"), req("claude-code").profile)
        self.assertEqual(out[:2], ("infra_error", "provider_error"))

    def test_assigned_solver_must_be_in_the_profile(self):
        r = req("codex", solvers="claude-code")          # assignment outside the profile
        self.assertEqual(self.provider().solve(r).status, "provider_error")
