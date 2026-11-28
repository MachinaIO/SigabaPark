"""The Lean worker's file queue (offline: the real serve loop in a thread with fake handlers, no
Docker, no Lean): round trips, timeouts and dead workers as infrastructure errors, malformed
responses failing closed, strict request validation and size caps, the io directories' permission
bits, and the container command (no token reaches it)."""

from __future__ import annotations

import io as _io
import json
import os
import stat
import threading
import time
from contextlib import redirect_stdout
from pathlib import Path

from ci.learning import cli, evaluate as EV, leanworker as LW
from ci.learning.tests.helpers import TempCase

IMAGE = "ghcr.io/machinaio/sigaba-neo-env@sha256:" + "1" * 64
GEN = {"role": "design", "family_id": "avoid-word", "generator_id": "seed-word", "version": 1,
       "path": "generators/design/avoid-word/seed-word/v0001", "levels": 2, "seed_bits": 8}
PROFILE = {"budget": {"lean_seconds": 30, "wall_seconds": 60}}


def sreq(bits="0110"):
    return EV.SolverRequest("design", PROFILE, b"notebook", "0" * 64, "avoid-word",
                            "SigabaNeo.Benchmark.Fixture.avoidDesignFamily",
                            "SigabaNeoStd.Benchmarks.Families.AvoidWordDesign", bits,
                            f"SigabaNeo.Benchmark.Target X {bits!r}")


class FakeHandlers:
    def __init__(self):
        self.calls = []

    def sample(self, req):
        self.calls.append(("sample", req["level"], req["seed"]))
        if req["seed"] == "11111111":
            raise EV.GenerationError("the kernel did not confirm the sampled descriptor")
        return f"{req['level']:02b}" + req["seed"]

    def verify(self, req):
        self.calls.append(("verify", req["request"]["descriptor_bits"]))
        ok = "proof" in req["solution"]["module_text"]
        return {"verdict": "accepted" if ok else "rejected",
                "theorem_sha256": "sha256:" + "5" * 64 if ok else None, "certified_value": None}


class Worker(TempCase):
    def setUp(self):
        super().setUp()
        self.io = LW.prepare_io(self.tmp / "io")
        self.h = FakeHandlers()
        self.thread = None
        saved = LW.log
        LW.log = lambda msg: None
        self.addCleanup(setattr, LW, "log", saved)

    def start(self, handlers=None, **kw):
        self.thread = threading.Thread(target=LW.serve, args=(self.io, handlers or self.h),
                                       kwargs={"poll": 0.01, "heartbeat_every": 0.05, **kw},
                                       daemon=True)
        self.thread.start()
        self.addCleanup(self.stop)

    def stop(self):
        if self.thread is not None and self.thread.is_alive():
            try:
                LW.Client(self.io, poll=0.01).stop(5)
            except LW.WorkerError:
                pass
            self.thread.join(5)

    def client(self, **kw):
        return LW.Client(self.io, poll=0.01, **kw)


class RoundTrip(Worker):
    def test_ping_sample_verify(self):
        self.start()
        c = self.client()
        self.assertTrue(c.ping(5))
        s = LW.ContainerSampler(self.io, timeout=5, client=c)
        self.assertEqual(s.sample(GEN, 1, "01010101"), "0101010101")
        with self.assertRaises(EV.GenerationError) as e:
            s.sample(GEN, 0, "11111111")
        self.assertIn("kernel did not confirm", str(e.exception))
        v = LW.ContainerVerifier(self.io, slack=5, client=c)
        good = v.verify(sreq(), {"module_text": "theorem solve := proof", "theorem": "A.solve"})
        self.assertEqual(good["verdict"], "accepted")
        self.assertEqual(v.verify(sreq(), {"module_text": "nope", "theorem": "A.solve"})["verdict"],
                         "rejected")
        self.assertEqual([k[0] for k in self.h.calls], ["sample", "sample", "verify", "verify"])
        self.assertTrue(c.stop(5))
        self.thread.join(5)
        self.assertFalse(self.thread.is_alive())
        hb = json.loads((self.io / "responses" / LW.HEARTBEAT).read_text())
        self.assertEqual(hb["state"], "stopped")

    def test_sequential_in_id_order(self):
        c = self.client()
        ids = [c.send({"kind": "ping"}) for _ in range(5)]
        self.start(max_requests=5)
        self.thread.join(5)
        order = sorted(ids)
        self.assertEqual(ids, order)
        for rid in ids:
            self.assertEqual(c.wait(rid, "ping", 1)["status"], "ok")

    def test_responses_and_dirs_permissions(self):
        self.start()
        c = self.client()
        c.ping(5)
        for d in (self.io, self.io / "requests", self.io / "responses"):
            self.assertEqual(stat.S_IMODE(os.stat(d).st_mode), 0o755, d)
        for f in (self.io / "responses").iterdir():
            self.assertEqual(stat.S_IMODE(os.stat(f).st_mode), 0o644, f)
        for f in (self.io / "requests").iterdir():
            self.assertEqual(stat.S_IMODE(os.stat(f).st_mode), 0o644, f)


class HostDirs(TempCase):
    def test_prepare_io_modes_whatever_the_umask(self):
        old = os.umask(0o077)
        try:
            io = LW.prepare_io(self.tmp / "io")
        finally:
            os.umask(old)
        for d in (io, io / "requests", io / "responses"):
            self.assertEqual(stat.S_IMODE(os.stat(d).st_mode), 0o755)
            self.assertEqual(os.stat(d).st_uid, os.getuid())

    def test_prepare_io_refuses_non_empty_or_symlink(self):
        (self.tmp / "io").mkdir()
        (self.tmp / "io" / "x").write_text("")
        with self.assertRaises(LW.ProtocolError):
            LW.prepare_io(self.tmp / "io")
        (self.tmp / "link").symlink_to(self.tmp / "io")
        with self.assertRaises(LW.ProtocolError):
            LW.prepare_io(self.tmp / "link")

    def test_worker_refuses_dirs_lean_could_write(self):
        io = LW.prepare_io(self.tmp / "io")
        with self.assertRaises(LW.ProtocolError):       # owned by Lean's uid
            LW.secure_io(io, os.getuid())
        os.chmod(io / "requests", 0o777)
        with self.assertRaises(LW.ProtocolError):       # writable by others
            LW.secure_io(io, None)
        os.chmod(io / "requests", 0o755)
        LW.secure_io(io, os.getuid() + 1)


class Failures(Worker):
    def test_timeout_is_infra(self):
        # no worker at all: a fresh heartbeat-less queue
        c = self.client(stale=0.1)
        with self.assertRaises(EV.GenerationError):
            LW.ContainerSampler(self.io, timeout=0.3, client=c).sample(GEN, 0, "01010101")
        v = LW.ContainerVerifier(self.io, slack=0, client=c)
        req = sreq()
        req.profile = {"budget": {"lean_seconds": 1}}
        t0 = time.monotonic()
        self.assertEqual(v.verify(req, {"module_text": "proof", "theorem": "t"})["verdict"],
                         "error")
        self.assertLess(time.monotonic() - t0, 1.5)     # the stale heartbeat cut it short

    def test_slow_worker_times_out(self):
        class Slow(FakeHandlers):
            def verify(self, req):
                time.sleep(1.0)
                return super().verify(req)
        self.start(Slow())
        req = sreq()
        req.profile = {"budget": {"lean_seconds": 1}}
        v = LW.ContainerVerifier(self.io, slack=-0.7, client=self.client())
        self.assertEqual(v.verify(req, {"module_text": "proof", "theorem": "t"})["verdict"],
                         "error")

    def test_dead_worker_is_infra(self):
        self.start(max_requests=1)
        c = self.client(stale=0.2)
        c.ping(5)
        self.thread.join(5)                      # the worker is gone
        (self.io / "responses" / LW.HEARTBEAT).unlink(missing_ok=True)
        with self.assertRaises(EV.GenerationError) as e:
            LW.ContainerSampler(self.io, timeout=30, client=c).sample(GEN, 0, "01010101")
        self.assertIn("not alive", str(e.exception))

    def _answer(self, resp_for):
        """A fake worker that answers each request with `resp_for(req)`."""
        stop = threading.Event()

        def loop():
            seen = set()
            while not stop.is_set():
                LW.write_atomic(self.io / "responses", LW.HEARTBEAT,
                                {"state": "serving", "time": time.time(), "pid": 1})
                for n in sorted(os.listdir(self.io / "requests")):
                    if n.endswith(".json") and n not in seen:
                        seen.add(n)
                        req = json.loads((self.io / "requests" / n).read_text())
                        r = resp_for(req)
                        p = self.io / "responses" / n
                        p.write_text(r if isinstance(r, str) else json.dumps(r))
                time.sleep(0.01)
        t = threading.Thread(target=loop, daemon=True)
        t.start()
        self.addCleanup(lambda: (stop.set(), t.join(2)))

    def test_malformed_responses_fail_closed(self):
        base = lambda req: {"schema": LW.RESPONSE_SCHEMA, "id": req["id"], "kind": req["kind"]}
        bad = [
            lambda req: "not json",
            lambda req: {**base(req), "id": "0" * 20, "status": "ok"},          # another id
            lambda req: {**base(req), "status": "ok", "result": {"verdict": "accepted"}},
            lambda req: {**base(req), "status": "ok",
                         "result": {"verdict": "solved", "theorem_sha256": None,
                                    "certified_value": None}},
            lambda req: {**base(req), "status": "ok", "extra": 1,
                         "result": {"verdict": "accepted", "theorem_sha256": None,
                                    "certified_value": None}},
            lambda req: {**base(req), "status": "ok",
                         "result": {"verdict": "rejected", "theorem_sha256": None,
                                    "certified_value": {"kind": "N", "value": 3}}},
            lambda req: {**base(req), "status": "weird"},
            lambda req: {**base(req), "status": "ok", "descriptor_bits": "01x"},
        ]
        which = {"f": bad[0]}
        self._answer(lambda req: which["f"](req))
        c = self.client()
        for f in bad:
            which["f"] = f
            v = LW.ContainerVerifier(self.io, slack=2, client=c).verify(
                sreq(), {"module_text": "proof", "theorem": "t"})
            self.assertEqual(v["verdict"], "error", f)
            with self.assertRaises(EV.GenerationError):
                LW.ContainerSampler(self.io, timeout=2, client=c).sample(GEN, 0, "01010101")


class Validation(Worker):
    def req(self, **body):
        return {"schema": LW.REQUEST_SCHEMA, "id": "a" * 20, **body}

    def test_strict_shapes(self):
        ok = self.req(kind="sample", generator=dict(GEN), level=1, seed="01010101")
        LW.check_request(ok, "a" * 20)
        bad = [
            dict(ok, kind="eval"),
            dict(ok, extra=1),
            dict(ok, seed="0101"),                                   # not k bits
            dict(ok, level=2),                                       # >= levels
            dict(ok, level=True),
            dict(ok, generator=dict(GEN, path="generators/design/../../etc")),
            dict(ok, generator=dict(GEN, family_id="Avoid_Word")),
            dict(ok, generator={k: v for k, v in GEN.items() if k != "levels"}),
            dict(ok, id="b" * 20),
        ]
        for b in bad:
            with self.assertRaises(LW.ProtocolError, msg=str(b)[:200]):
                LW.check_request(b, "a" * 20)

    def test_verify_caps(self):
        r = {"role": "design", "family_id": "avoid-word", "lean_family": "A.b",
             "lean_module": "A.B", "descriptor_bits": "01", "target": "T",
             "notebook_sha256": "0" * 64, "lean_seconds": 10}
        ok = self.req(kind="verify", request=r, solution={"module_text": "x", "theorem": "t"})
        LW.check_request(ok, "a" * 20)
        big = "x" * (LW.MAX_MODULE_BYTES + 1)
        for b in (dict(ok, solution={"module_text": big, "theorem": "t"}),
                  dict(ok, solution={"module_text": "é" * (LW.MAX_MODULE_BYTES // 2 + 1),
                                     "theorem": "t"}),
                  dict(ok, request=dict(r, lean_family="A b; #eval")),
                  dict(ok, request=dict(r, lean_seconds=0)),
                  dict(ok, request=dict(r, descriptor_bits="012"))):
            with self.assertRaises(LW.ProtocolError):
                LW.check_request(b, "a" * 20)

    def test_host_rejects_oversized_solution_without_sending(self):
        v = LW.ContainerVerifier(self.io, slack=1, client=self.client())
        big = "x" * (LW.MAX_MODULE_BYTES + 1)
        self.assertEqual(v.verify(sreq(), {"module_text": big, "theorem": "t"})["verdict"],
                         "rejected")
        self.assertEqual(v.verify(sreq(), {"module_text": 3, "theorem": "t"})["verdict"],
                         "rejected")
        self.assertEqual(os.listdir(self.io / "requests"), [])

    def test_worker_answers_invalid_requests(self):
        self.start()
        rid = "f" * 20
        p = self.io / "requests" / f"{rid}.json"
        p.write_text(json.dumps({"schema": LW.REQUEST_SCHEMA, "id": rid, "kind": "eval"}))
        r = self.client().wait(rid, "?", 5)
        self.assertEqual((r["status"], r["error"]), ("error", "invalid"))
        rid2 = "e" * 20
        tmp = self.io / "requests" / ".big.tmp"  # written whole, then renamed (as the host does)
        tmp.write_bytes(b" " * (LW.MAX_REQUEST_BYTES + 1))
        tmp.rename(self.io / "requests" / f"{rid2}.json")
        r = self.client().wait(rid2, "?", 5)
        self.assertEqual(r["error"], "invalid")
        self.assertIn("too large", r["reason"])
        self.assertTrue(self.client().ping(5))          # still serving


class Container(TempCase):
    def test_docker_argv(self):
        argv = LW.docker_argv(IMAGE, self.tmp, self.tmp / "io", "sigaba-lean-1")
        self.assertEqual(argv[:3], ["docker", "run", "-d"])
        for flag in ("--network none", "--read-only", "--cap-drop ALL",
                     "--security-opt no-new-privileges", "--user 0:0",
                     "-e SIGABA_LEAN_UID=1000"):
            self.assertIn(flag, " ".join(argv))
        caps = [argv[i + 1] for i, x in enumerate(argv) if x == "--cap-add"]
        self.assertEqual(sorted(caps), ["CHOWN", "FOWNER", "SETGID", "SETUID"])
        self.assertIn(f"{self.tmp.resolve()}:/base:ro", argv)
        self.assertIn(f"{(self.tmp / 'io').resolve()}:/io", argv)
        envs = [argv[i + 1] for i, x in enumerate(argv) if x in ("-e", "--env")]
        self.assertTrue(all("=" in e for e in envs))     # never a host variable by name
        self.assertEqual(sorted(e.split("=")[0] for e in envs),
                         ["PYTHONDONTWRITEBYTECODE", "SIGABA_LEAN_UID"])
        text = " ".join(argv)
        for secret in ("CLAUDE_CODE_OAUTH_TOKEN", "ANTHROPIC_API_KEY", "CODEX",
                       "OPENAI_API_KEY", "--env-file", "GITHUB_TOKEN", "auth.json"):
            self.assertNotIn(secret, text)
        self.assertEqual(argv[argv.index("--entrypoint") + 1:argv.index("--entrypoint") + 6],
                         ["python3", IMAGE, "-m", "ci.learning.cli", "lean-worker"])
        for bad in ("ghcr.io/x:latest", "img@sha256:" + "1" * 63):
            with self.assertRaises(LW.ProtocolError):
                LW.docker_argv(bad, self.tmp, self.tmp, "n")
        with self.assertRaises(LW.ProtocolError):
            LW.docker_argv(IMAGE, self.tmp, self.tmp, "bad name; rm")

    def test_cli_command_ignores_the_environment(self):
        os.environ["CLAUDE_CODE_OAUTH_TOKEN"] = "sk-ant-oat01-secret"
        os.environ["SIGABA_CODEX_AUTH_FILE"] = str(self.tmp / "auth.json")
        try:
            buf = _io.StringIO()
            with redirect_stdout(buf):
                cli.main(["lean-worker-command", "--io", str(self.tmp / "io"), "--name", "w",
                          "--image", IMAGE, "--base", str(self.tmp)])
        finally:
            del os.environ["CLAUDE_CODE_OAUTH_TOKEN"], os.environ["SIGABA_CODEX_AUTH_FILE"]
        out = buf.getvalue()
        self.assertNotIn("secret", out)
        self.assertNotIn("auth.json", out)
        self.assertEqual(json.loads(out)["argv"][0], "docker")


class EvaluatorFlags(TempCase):
    def test_exactly_one_lean_backend(self):
        from argparse import Namespace
        pol = {"evaluator": {"enabled": True, "provider": "mock", "max_trials_per_run": 1},
               "profiles": [{"profile_id": "p", "role": "design", "provider": "mock",
                             "model": "m", "settings": {}, "budget": {}}]}
        saved = dict(EV.PROVIDERS)
        EV.PROVIDERS["mock"] = lambda: EV.MockProvider()
        try:
            a = Namespace(dry_run=False, core="/core", workdir="/w", lean_worker="/io", base=".")
            with self.assertRaises(cli.CliError):
                cli._evaluator(a, pol, "design")
            a = Namespace(dry_run=False, core=None, workdir=None, lean_worker=None, base=".")
            with self.assertRaises(cli.CliError):
                cli._evaluator(a, pol, "design")
            a = Namespace(dry_run=False, core=None, workdir=None,
                          lean_worker=str(self.tmp), base=".")
            _, prov, _, s, v = cli._evaluator(a, pol, "design")
            self.assertIsInstance(s, LW.ContainerSampler)
            self.assertIsInstance(v, LW.ContainerVerifier)
            # not authorized: no Lean backend needed
            pol["evaluator"]["enabled"] = False
            a = Namespace(dry_run=False, core=None, workdir=None, lean_worker=None, base=".")
            self.assertIsNone(cli._evaluator(a, pol, "design")[1])
        finally:
            EV.PROVIDERS.clear()
            EV.PROVIDERS.update(saved)


class LeanEnvironment(TempCase):
    def test_no_credential_reaches_lean(self):
        from ci.learning import lean_iface as LI
        env = LI.lean_env({"LEAN_PATH": "/x"}, base={
            "PATH": "/bin", "HOME": "/h", "CLAUDE_CODE_OAUTH_TOKEN": "t", "ANTHROPIC_API_KEY": "k",
            "SIGABA_CODEX_AUTH_FILE": "/a", "CODEX_AUTH_JSON": "{}", "GITHUB_TOKEN": "g",
            "SIGABA_LEAN_UID": "1000", "LEAN_SRC_PATH": "/s"})
        self.assertEqual(env, {"PATH": "/bin", "HOME": "/h", "LEAN_PATH": "/x"})


import unittest as _unittest


class EngineShapedVerifyRequest(_unittest.TestCase):
    """Regression: the engine passes notebook hashes as `sha256:<hex>` (the first hosted cycle's
    verify requests were refused by the worker's own validation before reaching Lean)."""

    def test_engine_request_passes_validation(self):
        from ci.learning import evaluate as EV, leanworker as W
        profile = {"budget": {"lean_seconds": 600}}
        bits = "0110"
        req = EV.SolverRequest("design", profile, b"", "sha256:" + "e" * 64, "avoid-word",
                               "SigabaNeo.Benchmark.Fixture.avoidDesignFamily",
                               "SigabaNeoStd.Benchmarks.Families.AvoidWordDesign", bits,
                               f"SigabaNeo.Benchmark.Target X {bits!r}", "codex")
        sent = {}

        class FakeClient:
            def call(self, body, timeout):
                sent["body"] = {"schema": W.REQUEST_SCHEMA, "id": "r1", **body}
                W.check_request(sent["body"], "r1")        # the worker's validation
                return {"schema": W.RESPONSE_SCHEMA, "id": "r1", "kind": "verify",
                        "status": "ok", "result": {"verdict": "accepted",
                                                   "theorem_sha256": None,
                                                   "certified_value": None}}

        v = W.ContainerVerifier(Path("/nonexistent"), client=FakeClient())
        out = v.verify(req, {"module_text": "theorem solve : True := trivial",
                             "theorem": "Answers.Solution.solve"})
        self.assertEqual(out["verdict"], "accepted")
