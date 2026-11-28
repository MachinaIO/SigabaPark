"""The periodic selection cycle, designation pull requests and the pointer (offline: a mock
provider, a fake sampler and verifier, a fake GitHub)."""

import json
import random
from fractions import Fraction
from pathlib import Path

from ci.learning import activation as A, canon, cli, cycle as CY, decide as DE, \
    evaluate as EV, notebooks as NB, policy as POL, report, route as RT, sampling, schema, stats
from ci.learning.records import Store
from ci.learning.tests.helpers import (T0, TempCase, certify_generator, family, policy)
from ci.learning.tests.test_evaluate import OLD, Sampler, Verifier, smart, usage

BOT = "sigaba-park-gate[bot]"


def good(i: int, extra: str = "") -> bytes:
    return f"GOOD {i:03d}{extra}\n".encode()


def bad(i: int) -> bytes:
    return f"bad {i:03d}\n".encode()


class CycleCase(TempCase):
    def setUp(self):
        super().setUp()
        pol = policy(families=[family("fam-a"), family("fam-b"),
                               family("fam-c", role="cryptanalysis")])
        pol["promotion"]["provisional_within_family"] = True
        self.setup_state(pol)

    def setup_state(self, pol):
        import shutil
        shutil.rmtree(self.tmp / "records", ignore_errors=True)
        shutil.rmtree(self.tmp / "base", ignore_errors=True)
        self.pol = pol
        self.make_base(pol, notebooks={"design": OLD})
        self.store = Store(self.tmp / "records")
        self.store.append([A.activate(self.store, self.base, pol, "design", "0" * 40, None, None,
                                      "maint", "admin", "2027-01-01T00:00:00Z",
                                      bootstrap=True)["record"]])
        for fam, gen in (("fam-a", "ga"), ("fam-b", "gb")):
            certify_generator(self.store, self.base, pol, fam, gen, levels=2)
        self.rng = sampling.RandomSource(random.Random(7).randbytes)
        self.provider = EV.MockProvider(smart)
        self.n = 0

    def candidate(self, data: bytes, pr: int | None = None) -> dict:
        self.n += 1
        pr = pr or self.n
        head = f"{pr:040x}"
        f = self.make_fetched([("notebooks/design.md", "modified", data)], f"pr-{pr}", head)
        r = RT.route(self.base, f, "someone", "write", pr=pr, event="cycle")
        self.assertEqual(r["route"], "notebook", r["problems"])
        return {"pr": pr, "head": head, "role": "design", "route": r, "bytes": data}

    def evaluator(self, role):
        if role != "design":
            return None, "no evaluation profile for this role", None, None
        return self.provider, "", Sampler(), Verifier()

    def cycle(self, cands, publish=True, provider=None, pending=()):
        if provider is not None:
            self.provider = provider
        res = CY.run_cycle(store=self.store, base=self.base, pol=self.pol, candidates=cands,
                           evaluator=self.evaluator, pending_roles=pending, rng=self.rng,
                           clock=lambda: T0, as_of=T0)
        if publish:
            self.store.append(res["records"])
        return res

    def kinds(self, res, kind):
        return [r for r in res["records"] if r["schema"] == f"sigaba.learning.{kind}.v1"]


class Budget(CycleCase):
    def test_budget_fixed_and_cap(self):
        """Exactly tasks x (1 + min(n, 30)) trials, whatever the number of candidates."""
        for n in (1, 50):
            self.setUp()
            cands = [self.candidate(bad(i)) for i in range(n)]
            res = self.cycle(cands)
            trials = self.kinds(res, "trial")
            self.assertEqual(len(trials), 10 * (1 + min(n, 30)))
            self.assertEqual(len(self.provider.calls), 10 * (1 + min(n, 30)))
            con = self.kinds(res, "contract")[0]
            self.assertEqual((con["stage"], con["trials_planned"], con["cycle"]["tasks"],
                              con["cycle"]["bonferroni_m"]),
                             ("cycle", 10 * (1 + min(n, 30)), 10, min(n, 30)))
            # first come: the first 30 candidates, in order
            self.assertEqual([a["pr"] for a in con["arms"][1:]],
                             [c["pr"] for c in cands[:30]])
            self.assertEqual(len(self.kinds(res, "comparison")), min(n, 30))
            self.assertEqual(res["roles"]["cryptanalysis"]["status"], "awaiting_evaluator")

    def test_same_tasks_for_every_arm(self):
        res = self.cycle([self.candidate(good(1)), self.candidate(bad(2))])
        by_task = {}
        for t in self.kinds(res, "trial"):
            by_task.setdefault(t["pair_id"], set()).add((t["seed_commitment"],
                                                         t["descriptor_sha256"]))
        self.assertEqual(sorted(by_task), list(range(10)))
        self.assertTrue(all(len(v) == 1 for v in by_task.values()))
        rev = self.kinds(res, "reveal")[0]
        self.assertEqual(len(rev["items"]), 10)
        self.assertTrue(all(sampling.verify_reveal(rev["contract_id"], i) for i in rev["items"]))
        for comp in self.kinds(res, "comparison"):
            self.assertEqual(A.recompute(self.store, comp), [])

    def test_calibration_only_cycle(self):
        res = self.cycle([])
        self.assertEqual(res["roles"]["design"]["status"], "calibration_only")
        self.assertEqual(len(self.kinds(res, "trial")), 10)
        self.assertEqual(self.kinds(res, "comparison"), [])
        cals = self.kinds(res, "calibration")
        self.assertEqual(sum(c["n"] for c in cals), 10)
        self.assertTrue(all(c["reference_notebook_sha256"] == canon.sha256_bytes(OLD)
                            for c in cals))
        rec = self.kinds(res, "cycle")[0]
        self.assertEqual((rec["status"], rec["winner"]), ("calibration_only", None))

    def test_awaiting_evaluator_records_nothing(self):
        self.evaluator = lambda role: (None, "the evaluator is disabled", None, None)
        res = self.cycle([self.candidate(good(1))])
        self.assertEqual(res["status"], "awaiting_evaluator")
        self.assertEqual((res["records"], res["designations"], res["comments"]), ([], [], []))

    def test_pending_designation_skips_the_role(self):
        res = self.cycle([self.candidate(good(1))], pending=("design",))
        self.assertEqual(res["roles"]["design"]["status"], "pending_designation")
        self.assertEqual(res["records"], [])


class Selection(CycleCase):
    def test_bonferroni_and_winner(self):
        cands = [self.candidate(good(1, " longer text")), self.candidate(good(2)),
                 self.candidate(bad(3))]
        res = self.cycle(cands)
        comps = {c["pr"]: c for c in self.kinds(res, "comparison")}
        lb = stats.cp_union(10, 0, 10, Fraction(1, 20) / 3)["lower_bound"]
        for pr in (1, 2):
            self.assertEqual((comps[pr]["w"], comps[pr]["l"], comps[pr]["family_size"]),
                             (10, 0, 3))
            self.assertEqual(comps[pr]["lower_bound"], lb)
            self.assertEqual(comps[pr]["verdict"], "pass_performance")
        # ten shared tasks cannot tell equal notebooks apart: not passing
        self.assertNotIn(comps[3]["verdict"], A.PASSING)
        # equal LB: the shorter candidate wins
        rec = self.kinds(res, "cycle")[0]
        self.assertEqual(rec["winner"]["pr"], 2)
        self.assertEqual(rec["pointer"]["notebook_sha256"], canon.sha256_bytes(good(2)))
        self.assertEqual(rec["pointer_sha256"], canon.digest(rec["pointer"]))
        self.assertEqual(rec["pointer"]["comparison_ids"], [comps[2]["record_id"]])
        (d,) = res["designations"]
        self.assertEqual(set(d["files"]), {"active/design.json", "notebooks/design.md"})
        self.assertEqual(d["files"]["notebooks/design.md"], good(2))
        self.assertTrue(CY.BRANCH.fullmatch(d["branch"]))
        notes = {c["pr"]: c for c in res["comments"]}
        self.assertTrue(notes[2]["winner"] and CY.PLACEHOLDER in notes[2]["body"])
        self.assertTrue(all(c["close"] for c in notes.values()))
        self.assertIn(rec["contract_id"], notes[1]["body"])

    def test_tie_breaks_on_order(self):
        res = self.cycle([self.candidate(good(5)), self.candidate(good(4))])
        self.assertEqual(self.kinds(res, "cycle")[0]["winner"]["pr"], 1)

    def test_no_winner(self):
        res = self.cycle([self.candidate(bad(1)), self.candidate(bad(2))])
        rec = self.kinds(res, "cycle")[0]
        self.assertIsNone(rec["winner"])
        # the first cycle publishes the first pointer (curriculum only): no notebook file
        (d,) = res["designations"]
        self.assertEqual(set(d["files"]), {"active/design.json"})
        self.assertEqual(rec["pointer"]["notebook_sha256"], canon.sha256_bytes(OLD))
        self.assertTrue(all(not c["winner"] for c in res["comments"]))

    def test_provisional_needs_policy(self):
        pol = json.loads(json.dumps(self.pol))
        pol["promotion"]["provisional_within_family"] = False
        self.setup_state(pol)
        res = self.cycle([self.candidate(good(1))])
        comp = self.kinds(res, "comparison")[0]
        self.assertEqual(comp["verdict"], "inconclusive")
        self.assertIsNone(self.kinds(res, "cycle")[0]["winner"])

    def test_infra_error_candidate_cannot_win(self):
        broken = good(9)

        def behavior(req):
            if req.notebook == broken:
                raise RuntimeError("provider down")
            return smart(req)
        res = self.cycle([self.candidate(broken), self.candidate(good(2, "xx"))],
                         provider=EV.MockProvider(behavior))
        comps = {c["pr"]: c for c in self.kinds(res, "comparison")}
        self.assertEqual((comps[1]["verdict"], comps[1]["n"]), ("infra_error", 0))
        self.assertEqual(comps[2]["verdict"], "pass_performance")
        self.assertEqual(self.kinds(res, "cycle")[0]["winner"]["pr"], 2)
        bt = [t for t in self.kinds(res, "trial")
              if t["notebook_sha256"] == canon.sha256_bytes(broken)]
        self.assertEqual(len(bt), 1)                       # stopped after one task
        self.assertEqual((bt[0]["outcome"], bt[0]["retries"]), ("infra_error", 1))

    def test_incumbent_infra_error_stops(self):
        def behavior(req):
            if req.notebook == OLD:
                raise RuntimeError("provider down")
            return smart(req)
        res = self.cycle([self.candidate(good(1))], provider=EV.MockProvider(behavior))
        rec = self.kinds(res, "cycle")[0]
        self.assertEqual((rec["status"], rec["winner"]), ("infra_error", None))
        self.assertEqual(self.kinds(res, "comparison")[0]["verdict"], "infra_error")
        self.assertEqual(len(self.kinds(res, "reveal")[0]["items"]), 1)   # never resampled

    def test_generation_error(self):
        res = CY.run_cycle(store=self.store, base=self.base, pol=self.pol,
                           candidates=[self.candidate(good(1))],
                           evaluator=lambda r: (self.provider, "", Sampler(fail=True),
                                                Verifier()) if r == "design" else
                           (None, "", None, None), rng=self.rng, clock=lambda: T0, as_of=T0)
        self.assertEqual(res["roles"]["design"]["status"], "infra_error")
        self.assertEqual(self.provider.calls, [])


class Curriculum(CycleCase):
    def test_exploration_then_calibrated(self):
        counter = {}

        def half(req):
            """Solves every other task of each arm: p = 0.5, inside [lo, hi]."""
            k = req.descriptor_bits[:2] + req.family_id
            counter[k] = counter.get(k, 0) + 1
            if counter[k] % 2:
                return EV.SolverResponse("answered", {"module_text": "proof", "theorem": "t"},
                                         usage(), "mock-1")
            return EV.SolverResponse("no_answer", None, usage(), "mock-1")
        pol = json.loads(json.dumps(self.pol))
        pol["curriculum"]["exploration_fraction"] = "0.5"
        self.setup_state(pol)
        self.provider = EV.MockProvider(half)
        kinds, designated, cycles = [], [], 20
        for i in range(cycles):
            res = self.cycle([])
            con = self.kinds(res, "contract")[0]
            kinds.append(con["cycle"]["curriculum"])
            # the designation is merged before the next cycle
            designated.append(bool(res["designations"]))
            for d in res["designations"]:
                (self.base / "active").mkdir(exist_ok=True)
                (self.base / "active" / "design.json").write_bytes(
                    d["files"]["active/design.json"])
            if i == 0:
                self.assertEqual(len(con["mixture"]), 4)     # 2 generators x 2 levels
                self.assertEqual({tuple(m["weight"]) for m in con["mixture"]}, {(1, 4)})
        self.assertEqual(kinds[0], "exploration")
        self.assertEqual(kinds[-1], "calibrated")
        cals = self.store.read("calibration")
        self.assertEqual(sum(c["n"] for c in cals), 10 * cycles)
        # while some arm still needs samples, half of the weight explores it
        mixed = [c for c in self.store.read("contract")
                 if c["cycle"]["curriculum"] == "calibrated" and len(c["mixture"]) > 2]
        self.assertTrue(mixed)
        # once every arm is calibrated: family-balanced over the eligible arms, one level per
        # generator
        con = self.store.read("contract")[-1]
        self.assertEqual(sorted((m["family_id"], tuple(m["weight"])) for m in con["mixture"]),
                         [("fam-a", (1, 2)), ("fam-b", (1, 2))])
        # a pointer is designated exactly when the curriculum changed (always the first time)
        recs = self.store.read("cycle")
        self.assertEqual(designated, [r["curriculum_changed"] for r in recs])
        self.assertTrue(designated[0])
        self.assertLess(sum(designated), cycles)
        self.assertEqual(CY.read_pointer(self.base, "design")["curriculum"]["kind"],
                         "calibrated")


class Designation(CycleCase):
    def win(self):
        res = self.cycle([self.candidate(good(1)), self.candidate(bad(2))])
        rec = self.kinds(res, "cycle")[0]
        self.assertIsNotNone(rec["winner"])
        return res, rec

    def designation_route(self, files, author=BOT, permission="none", name="desig"):
        rows = [(p, "modified" if p.startswith("notebooks/") else "added", data)
                for p, data in files.items()]
        f = self.make_fetched(rows, name, "d" * 40)
        return RT.route(self.base, f, author, permission, pr=99)

    def decide(self, route):
        return DE.decide(route, store=self.store, base=self.base)

    def test_valid_designation_and_activation(self):
        res, rec = self.win()
        files = res["designations"][0]["files"]
        r = self.designation_route(files)
        self.assertEqual(r["route"], "designation", r["problems"])
        d = self.decide(r)
        self.assertEqual((d["conclusion"], d["labels"]), ("success", ["learning:designation"]),
                         d["comment"])
        # merged: the activation uses the cycle comparison (its own head differs)
        (self.base / "notebooks" / "design.md").write_bytes(good(1))
        (self.base / "active").mkdir(exist_ok=True)
        (self.base / "active" / "design.json").write_bytes(files["active/design.json"])
        out = A.activate(self.store, self.base, self.pol, "design", "e" * 40, 99, "d" * 40, BOT,
                         "none", "2027-01-15T08:00:00Z")
        ev = out["record"]
        self.assertEqual((ev["reason"], ev["comparison_ids"], ev["scope"], ev["provisional"]),
                         ("improvement", [rec["winner"]["comparison_id"]], "fresh_seed", True))
        self.store.append([ev])
        self.assertEqual(CY.pointer_problems(self.base, "design"), [])
        # the same designation is now stale (the incumbent changed)
        d = self.decide(self.designation_route(files, name="again"))
        self.assertEqual(d["conclusion"], "failure")
        self.assertIn("stale", d["comment"])

    def test_rejections(self):
        res, _ = self.win()
        files = dict(res["designations"][0]["files"])
        # a human author
        r = self.designation_route(files, "someone", "admin")
        self.assertEqual(r["route"], "rejected")
        # an extra file
        r = self.designation_route({**files, "dag/x.lean": b"x"})
        self.assertEqual(r["route"], "rejected")
        r = self.designation_route({**files, "notebooks/cryptanalysis.md": b"x\n"})
        self.assertEqual(r["route"], "rejected")
        # the bot may open nothing else
        r = self.designation_route({"notebooks/design.md": good(1)})
        self.assertEqual(r["route"], "rejected")
        # wrong bytes
        d = self.decide(self.designation_route({**files, "notebooks/design.md": good(7)}))
        self.assertEqual(d["conclusion"], "failure")
        # the winner left out
        d = self.decide(self.designation_route({"active/design.json":
                                                files["active/design.json"]}))
        self.assertEqual(d["conclusion"], "failure")
        # a pointer that differs from the record (even only in its curriculum)
        ptr = json.loads(files["active/design.json"])
        ptr["curriculum"]["mixture"] = ptr["curriculum"]["mixture"][:1]
        ptr["curriculum"]["mixture"][0]["weight"] = [1, 1]
        d = self.decide(self.designation_route({**files, "active/design.json":
                                                CY.pointer_bytes(ptr)}))
        self.assertEqual(d["conclusion"], "failure")
        self.assertIn("no cycle record", d["comment"])
        # duplicate keys are not accepted as a pointer
        dup = files["active/design.json"].replace(b'{', b'{"role": "design", ', 1)
        r = self.designation_route({**files, "active/design.json": dup})
        self.assertEqual(r["route"], "rejected")
        # a human cannot change active/ at all
        r = self.designation_route({"active/design.json": files["active/design.json"]},
                                   "someone", "admin")
        self.assertIn("active/", r["problems"][0])

    def test_curriculum_only_designation(self):
        res = self.cycle([self.candidate(bad(1))])
        (dsg,) = res["designations"]
        d = self.decide(self.designation_route(dsg["files"]))
        self.assertEqual(d["conclusion"], "success", d["comment"])

    def test_policy_change_is_stale(self):
        res, _ = self.win()
        files = res["designations"][0]["files"]
        pol = json.loads(json.dumps(self.pol))
        pol["curriculum"]["min_samples"] = 5
        self.set_policy(pol)
        d = self.decide(self.designation_route(files))
        self.assertEqual(d["conclusion"], "failure")


class NotebookAndGenerator(CycleCase):
    def test_notebook_pr_is_queued(self):
        c = self.candidate(good(1))
        d = DE.decide(dict(c["route"], event="pull_request_target"), store=self.store,
                      base=self.base)
        self.assertEqual((d["conclusion"], d["labels"], d["automerge"]),
                         ("failure", ["learning:queued"], False))
        self.assertIn("selection cycle", d["comment"])

    def test_generator_automerge_rule(self):
        base = self.make_base(trusted={"mode": "collaborators", "accept": ["listed"],
                                       "automerge": ["auto"]})
        for author, perm, want in (("someone", "write", True), ("listed", "read", False),
                                   ("auto", "read", True), ("someone", "maintain", True)):
            self.assertEqual(DE.automerge_author(base, {"author": author, "permission": perm}),
                             want, author)


class Schemas(CycleCase):
    def test_records_validate(self):
        res, _ = Designation.win(self)
        for r in res["records"]:
            self.assertEqual(schema.check_record(r), [], r["schema"])
        rec = self.kinds(res, "cycle")[0]
        self.assertEqual(schema.check(rec["pointer"], "active"), [])
        bad_ptr = dict(rec["pointer"], notebook_sha256="x")
        self.assertTrue(schema.check(bad_ptr, "active"))
        from ci.learning import contract as C
        arm = C.arm("candidate", NB.measure(b"x", self.pol))
        with self.assertRaises(ValueError):
            C.build(stage="confirm", role="design", scope="fresh_seed", provisional=False,
                    arms=[arm] * 3, mixture=[], excluded_families=[], trials_planned=1,
                    profile=self.pol["profiles"][0], pol=self.pol, calibration_snapshot=[])

    def test_policy_cycle_rules(self):
        p = policy()
        self.assertEqual(POL.cycle(p)["app_login"], BOT)
        p["cycle"] = {"tasks": 10, "max_candidates": 30, "alpha": "0.6", "delta_ni": "0.05",
                      "app_login": "human"}
        probs = POL.problems(p)
        self.assertTrue(any("cycle: alpha" in x for x in probs))
        self.assertTrue(any("app_login" in x for x in probs))
        p["cycle"] = {"tasks": 0, "max_candidates": 30, "alpha": "0.05", "delta_ni": "0.05"}
        self.assertTrue(POL.problems(p))
        shipped = POL.load(Path(__file__).resolve().parents[3] / "meta" / "learning.json")
        self.assertEqual(POL.cycle(shipped)["tasks"], 10)


class ReportCycle(CycleCase):
    def test_report_shows_cycle(self):
        res, rec = Designation.win(self)
        out = self.tmp / "rep"
        (self.base / "active").mkdir(exist_ok=True)
        (self.base / "active" / "design.json").write_bytes(
            res["designations"][0]["files"]["active/design.json"])
        data = report.build_report(str(self.tmp / "records"), str(out), as_of="2030-01-01",
                                   base=str(self.base))
        perf = data["roles"]["design"]["performance"]["points"]
        self.assertTrue(any(p.get("stage") == "cycle" for p in perf))
        s = data["roles"]["design"]["summary"]
        self.assertEqual((s["cycles"], s["last_cycle"]["winner_pr"]), (1, 1))
        # the pointer names the winner, but main still has the old notebook: reported
        self.assertFalse(s["pointer"]["consistent"])
        self.assertTrue(any(i["file"] == "active/design.json" for i in data["issues"]))
        alloc = data["roles"]["design"]["allocation"]["rows"]
        self.assertTrue(any(r["stage_group"] == "selection" for r in alloc))
        self.assertIn("Last selection cycle", (out / "index.html").read_text())


# -- GitHub fakes ----------------------------------------------------------------------------------


class FakeGitHub:
    def __init__(self, prs, files=None, perms=None, heads=None):
        self.prs, self.files, self.perms = prs, files or {}, perms or {}
        self.heads = heads or {}
        self.calls = []

    def graphql(self, query, variables):
        return {"repository": {"pullRequests": {"nodes": self.prs,
                                                "pageInfo": {"hasNextPage": False,
                                                             "endCursor": None}}}}

    def request(self, method, path, body=None):
        self.calls.append((method, path, body))
        if method == "GET":
            return self.get(path)
        if path.endswith("/git/blobs"):
            return {"sha": "b" * 40}
        if path.endswith("/git/trees"):
            return {"sha": "c" * 40}
        if path.endswith("/git/commits"):
            return {"sha": "d" * 40}
        if path.endswith("/pulls") and method == "POST":
            return {"number": 500, "html_url": "https://example.invalid/pull/500"}
        return {}

    def get(self, path):
        if "/collaborators/" in path:
            login = path.split("/collaborators/")[1].split("/")[0]
            if login not in self.perms:
                raise CY.HttpError(404, "Not Found")
            return {"permission": self.perms[login]}
        if path.endswith("/git/ref/heads/main"):
            return {"object": {"sha": "a" * 40}}
        if "/git/commits/" in path:
            sha = path.rsplit("/", 1)[1]
            return {"tree": {"sha": "t" * 40 if sha == "a" * 40 else sha[:39] + "f"}}
        if "/compare/" in path:
            head = path.split("...")[1]
            return {"files": [{"filename": "notebooks/design.md", "status": "modified"}]}
        if "/git/trees/" in path:
            sha = path.split("/git/trees/")[1]
            if sha.startswith("tree-"):
                return {"tree": [{"path": "design.md", "type": "blob", "mode": "100644",
                                  "sha": "blob-" + sha[5:], "size":
                                  len(self.files[sha[5:]])}]}
            return {"tree": [{"path": "notebooks", "type": "tree", "sha": "tree-" + sha}]}
        if "/git/blobs/" in path:
            head = path.split("/git/blobs/blob-")[1]
            import base64
            return {"encoding": "base64",
                    "content": base64.b64encode(self.files[head]).decode()}
        if "/pulls/" in path:
            n = int(path.rsplit("/", 1)[1])
            return {"state": "open", "head": {"sha": self.heads.get(n, f"{n:040x}")}}
        raise AssertionError(path)


def pr_node(n, ready=None, created="2027-01-01T00:00:00Z", draft=False, paths=None,
            author="someone", typename="User", branch=None, base="main"):
    paths = paths or ["notebooks/design.md"]
    return {"number": n, "isDraft": draft, "createdAt": created, "headRefOid": f"{n:040x}",
            "headRefName": branch or f"nb-{n}", "baseRefName": base, "isCrossRepository": False,
            "author": {"__typename": typename, "login": author},
            "files": {"totalCount": len(paths), "nodes": [{"path": p} for p in paths]},
            "timelineItems": {"nodes": [{"createdAt": ready}] if ready else []}}


class Collect(CycleCase):
    def fake_commit_tree(self, gh):
        # head commits resolve to a root tree "<head>" whose notebooks/ tree holds the file
        orig = gh.get

        def get(path):
            if "/git/commits/" in path and not path.endswith("a" * 40):
                return {"tree": {"sha": path.rsplit("/", 1)[1]}}
            return orig(path)
        gh.get = get
        return gh

    def test_fifo_cap_and_filters(self):
        pol = json.loads(json.dumps(self.pol))
        pol["cycle"] = {"tasks": 10, "max_candidates": 2, "alpha": "0.05", "delta_ni": "0.05"}
        self.set_policy(pol)
        prs = [pr_node(1, ready="2027-01-05T00:00:00Z"),               # ready late
               pr_node(2, created="2027-01-02T00:00:00Z"),
               pr_node(3, created="2027-01-03T00:00:00Z", draft=True),  # draft
               pr_node(4, created="2027-01-01T00:00:00Z", paths=["dag/x.lean"]),
               pr_node(5, created="2027-01-01T12:00:00Z", author="stranger"),  # not admitted
               pr_node(6, created="2027-01-04T00:00:00Z"),
               pr_node(7, created="2027-01-04T06:00:00Z"),               # over the cap
               pr_node(8, branch="learning/designation/cryptanalysis/0123456789ab",
                       paths=["active/cryptanalysis.json"], author="gate", typename="Bot")]
        files = {f"{n:040x}": good(n) for n in (1, 2, 5, 6, 7)}
        gh = self.fake_commit_tree(FakeGitHub(prs, files, perms={"someone": "write"}))
        self.pol = pol
        man = CY.collect(gh, "o/r", self.base, "e" * 40, self.tmp / "cands", pol)
        self.assertEqual([c["pr"] for c in man["candidates"]], [2, 6])
        self.assertEqual(man["pending_designations"], ["cryptanalysis"])
        self.assertEqual([s["pr"] for s in man["skipped"]], [5])
        self.assertEqual([d["pr"] for d in man["deferred"]], [7, 1])
        _, cands = CY.load_candidates(self.tmp / "cands" / "candidates.json")
        self.assertEqual(cands[0]["bytes"], good(2))
        self.assertEqual(cands[0]["route"]["notebook"]["sha256"], canon.sha256_bytes(good(2)))
        res = self.cycle(cands)
        self.assertEqual(len(self.kinds(res, "comparison")), 2)


class Apply(CycleCase):
    def test_apply_actions(self):
        res = self.cycle([self.candidate(good(1)), self.candidate(bad(2)),
                          self.candidate(bad(3))])
        out = self.tmp / "acts"
        CY.write_actions(res, out)
        gh = FakeGitHub([], heads={3: "9" * 40})         # #3 moved on since
        ran = []

        class R:
            returncode = 0
        rep = CY.apply_actions(gh, "o/r", out, run=lambda args, check: ran.append(args) or R())
        self.assertEqual(rep["designations"][0]["pr"], 500)
        self.assertEqual(ran, [["gh", "pr", "merge", "500", "-R", "o/r", "--auto", "--squash",
                                "--match-head-commit", "d" * 40]])
        posts = [(m, p, b) for m, p, b in gh.calls if m != "GET"]
        tree = next(b for m, p, b in posts if p.endswith("/git/trees"))
        self.assertEqual(sorted(e["path"] for e in tree["tree"]),
                         ["active/design.json", "notebooks/design.md"])
        ref = next(b for m, p, b in posts if p.endswith("/git/refs"))
        self.assertTrue(ref["ref"].startswith("refs/heads/learning/designation/design/"))
        comments = {p.split("/")[-2]: b["body"] for m, p, b in posts if p.endswith("/comments")}
        self.assertIn("https://example.invalid/pull/500", comments["1"])
        self.assertIn("stays open", comments["3"])
        closed = sorted(p.rsplit("/", 1)[1] for m, p, b in posts if m == "PATCH")
        self.assertEqual(closed, ["1", "2"])

    def test_malformed_actions_refused(self):
        out = self.tmp / "acts"
        out.mkdir()
        (out / "actions.json").write_text(json.dumps({"designations": [
            {"role": "design", "branch": "main", "title": "x", "body": "y",
             "files": {"active/design.json": "designations/design/active/design.json"}}],
            "comments": []}))
        with self.assertRaises(CY.CycleError):
            CY.apply_actions(FakeGitHub([]), "o/r", out, run=lambda *a, **k: None)


class Cli(CycleCase):
    def test_cycle_cli_dry_run_and_disabled(self):
        import contextlib
        import io
        recs = self.tmp / "clirecs"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = cli.main(["cycle", "--base", str(self.base), "--records", str(recs),
                             "--dry-run", "--publish", "--out", "-"])
        out = json.loads(buf.getvalue())
        self.assertEqual(code, 0, out)
        self.assertEqual(out["published"], [])
        self.assertFalse(recs.exists())
        pol = json.loads(json.dumps(self.pol))
        pol["evaluator"] = {"enabled": False, "provider": None, "max_trials_per_run": 0}
        self.set_policy(pol)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            cli.main(["cycle", "--base", str(self.base), "--records", str(recs), "--publish",
                      "--actions", str(self.tmp / "acts"), "--out", "-"])
        out = json.loads(buf.getvalue())
        self.assertEqual((out["status"], out["records"], out["actions"]),
                         ("awaiting_evaluator", [], False))
        self.assertFalse((self.tmp / "acts").exists())
