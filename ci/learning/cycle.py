"""The periodic selection cycle (README "Learning"; RECORDS.md, "Selection cycles").

Notebook pull requests are candidates only. Every cycle (scheduled every 5 hours, or dispatched
by a maintainer) spends a fixed budget that does not grow with the number of candidates:

* `collect` (trusted, read-only GitHub access) lists the open, ready notebook pull requests,
  first come first served by the time they last became ready for review (else their creation),
  re-routes each one from its head as data (`fetch` + `route`, the author admission included) and
  keeps at most `cycle.max_candidates` admitted ones over all roles. Later ones stay queued.
* `run_cycle` (the trusted evaluator) freezes, per role, one `cycle` contract (incumbent and
  candidates by exact bytes, the frozen mixture, `cycle.tasks`, policy and epoch), then draws
  `cycle.tasks` fresh tasks once from the OS CSPRNG (committed, revealed afterwards) and gives the
  same tasks to the incumbent and to every candidate, one trial each: at most
  `tasks x (1 + candidates)` trials per role. A role without candidates gets a calibration-only
  cycle (the incumbent's `tasks` trials).
* Each candidate gets a `cycle` comparison against the incumbent on the same tasks; the bound is
  `cp-union-v1` at `alpha / m` (Bonferroni over the `m` candidates of the role in this cycle).
  `pass_performance` when LB > 0, `pass_compression` when strictly shorter and LB >= -delta_NI
  (both within the cap, and provisional evidence only as the policy authorizes); the winner is
  the passing candidate with the largest LB (ties: shorter, then earlier). A candidate with an
  unresolved infrastructure error cannot win; tasks are never resampled.
* The incumbent's trials are calibration data (one calibration record per arm per cycle; the
  curriculum sums the compatible ones). The mixture is family-balanced over eligible arms, or,
  before any arm is calibrated, an `exploration` mixture uniform over every level of the usable
  generator versions.
* When a winner exists or the curriculum changed, the cycle record names the new current-best
  pointer `active/<role>.json` (and its canonical digest); `apply` (the gate's App, `main` only)
  opens the designation pull request, enables auto-merge, comments every evaluated candidate and
  closes it.
"""

from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import time
import urllib.error
import urllib.request
import uuid
from fractions import Fraction
from pathlib import Path
from typing import Callable

from . import activation as A, canon, contract as C, curriculum as CU, decide as DE, \
    evaluate as EV, notebooks as NB, policy as POL, route as RT, sampling, schema, stats
from .records import Store

PLACEHOLDER = "@@DESIGNATION_URL@@"
BRANCH = re.compile(r"learning/designation/(design|cryptanalysis)/[0-9a-f]{12}")
MAX_PAGES = 20


class CycleError(Exception):
    pass


# -- GitHub (stdlib only) --------------------------------------------------------------------------


class HttpError(Exception):
    def __init__(self, code: int, message: str):
        super().__init__(f"HTTP {code}: {message}")
        self.code = code


class GitHub:
    """REST and GraphQL calls with a token from the environment (never printed)."""

    def __init__(self, token: str | None = None, url: str = "https://api.github.com"):
        self.token = token if token is not None else (os.environ.get("GH_TOKEN") or
                                                      os.environ.get("GITHUB_TOKEN"))
        self.url = url

    def request(self, method: str, path: str, body=None):
        data = json.dumps(body).encode() if body is not None else None
        req = urllib.request.Request(self.url + path, data=data, method=method)
        req.add_header("Accept", "application/vnd.github+json")
        req.add_header("User-Agent", "sigaba-learning-cycle")
        if data is not None:
            req.add_header("Content-Type", "application/json")
        if self.token:
            req.add_header("Authorization", f"Bearer {self.token}")
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                raw = r.read()
        except urllib.error.HTTPError as e:
            raise HttpError(e.code, e.reason) from None
        return json.loads(raw) if raw else None

    def get(self, path: str):
        return self.request("GET", path)

    def graphql(self, query: str, variables: dict) -> dict:
        out = self.request("POST", "/graphql", {"query": query, "variables": variables})
        if not isinstance(out, dict) or out.get("errors") or "data" not in out:
            why = out.get("errors") if isinstance(out, dict) else out
            raise CycleError(f"GraphQL error: {str(why)[:500]}")
        return out["data"]


OPEN_PRS = """
query($owner: String!, $name: String!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 50, after: $after,
                 orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number isDraft createdAt headRefOid headRefName baseRefName isCrossRepository
        author { __typename login }
        files(first: 10) { totalCount nodes { path } }
        timelineItems(itemTypes: [READY_FOR_REVIEW_EVENT], last: 1) {
          nodes { ... on ReadyForReviewEvent { createdAt } }
        }
      }
    }
  }
}
"""


def open_pull_requests(gh, repo: str) -> list[dict]:
    owner, name = repo.split("/", 1)
    out, after = [], None
    for _ in range(MAX_PAGES):
        data = gh.graphql(OPEN_PRS, {"owner": owner, "name": name, "after": after})
        conn = data["repository"]["pullRequests"]
        out += conn["nodes"]
        if not conn["pageInfo"]["hasNextPage"]:
            return out
        after = conn["pageInfo"]["endCursor"]
    raise CycleError(f"more than {MAX_PAGES * 50} open pull requests")


def ready_at(pr: dict) -> str:
    """When the pull request last became ready for review (else its creation)."""
    nodes = [n for n in ((pr.get("timelineItems") or {}).get("nodes") or [])
             if isinstance(n, dict) and n.get("createdAt")]
    return nodes[-1]["createdAt"] if nodes else pr["createdAt"]


def pending_designations(prs: list[dict]) -> list[str]:
    """Roles with an open designation pull request (a branch of this repository named
    `learning/designation/<role>/...`): their cycle waits until it is merged or closed."""
    roles = set()
    for pr in prs:
        m = BRANCH.fullmatch(pr.get("headRefName") or "")
        if m and not pr.get("isCrossRepository") and pr.get("baseRefName") == "main":
            roles.add(m.group(1))
    return sorted(roles)


def permission(gh, repo: str, login: str) -> str:
    try:
        out = gh.get(f"/repos/{repo}/collaborators/{login}/permission")
    except HttpError as e:
        if e.code == 404:
            return "none"
        raise
    return str((out or {}).get("permission") or "none")


def collect(gh, repo: str, base: Path, main_sha: str, out: Path, pol: dict,
            dag_records: Path | None = None) -> dict:
    """The cycle's candidates (`candidates.json` in `out`, with one fetched directory each)."""
    from . import fetch as F
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo or "") or \
            not re.fullmatch(r"[0-9a-f]{40}", main_sha or ""):
        raise CycleError("bad repository or main revision")
    cap = POL.cycle(pol)["max_candidates"]
    prs = open_pull_requests(gh, repo)
    pending = pending_designations(prs)
    queue = []
    for pr in prs:
        files = pr.get("files") or {}
        paths = [n.get("path", "") for n in files.get("nodes") or []]
        author = pr.get("author") or {}
        if pr.get("isDraft") or pr.get("baseRefName") != "main" or \
                not 1 <= int(files.get("totalCount") or 0) <= 3 or \
                len(paths) != int(files.get("totalCount") or 0) or \
                not all(p.startswith("notebooks/") for p in paths) or \
                author.get("__typename") != "User" or not author.get("login"):
            continue
        queue.append((ready_at(pr), int(pr["number"]), pr))
    queue.sort(key=lambda x: (x[0], x[1]))
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    accepted, skipped, deferred, seen = [], [], [], {}
    for when, number, pr in queue:
        if len(accepted) >= cap:
            deferred.append({"pr": number, "reason": "over the cycle's candidate cap"})
            continue
        login, head = pr["author"]["login"], pr["headRefOid"]
        if not re.fullmatch(r"[0-9a-f]{40}", head or ""):
            skipped.append({"pr": number, "reason": "no head commit"})
            continue
        d = out / f"pr-{number}"
        try:
            F.fetch(repo, d, main_sha, head, gh.get)
            perm = permission(gh, repo, login)
        except (HttpError, SystemExit, OSError, ValueError, KeyError) as e:
            skipped.append({"pr": number, "reason": f"could not be read: {e}"[:500]})
            continue
        r = RT.route(base, d, login, perm, False, "cycle", number, dag_records)
        if r["route"] != "notebook" or not r["ok"]:
            skipped.append({"pr": number, "reason": "; ".join(r["problems"][:5])[:2000]
                            or f"route {r['route']}"})
            continue
        nb = r["notebook"]
        if nb["role"] in pending:
            deferred.append({"pr": number, "reason": "a designation pull request of the role "
                             "is open"})
            continue
        if nb["sha256"] in seen:
            deferred.append({"pr": number, "reason": f"the same bytes as #{seen[nb['sha256']]}"})
            continue
        seen[nb["sha256"]] = number
        (d / "route.json").write_text(json.dumps(r, indent=1, sort_keys=True) + "\n")
        accepted.append({"pr": number, "author": login, "head": head, "ready_at": when,
                         "role": nb["role"], "sha256": nb["sha256"], "dir": d.name})
    manifest = {"schema": "sigaba.learning.cycle-candidates.v1", "repo": repo,
                "main": main_sha, "pending_designations": pending, "candidates": accepted,
                "skipped": skipped, "deferred": deferred}
    (out / "candidates.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    return manifest


def load_candidates(path: Path) -> tuple[dict, list[dict]]:
    """The manifest and its candidates, each with its `route` and `bytes` (read from the fetched
    files, never trusted beyond what `run_cycle` re-checks)."""
    path = Path(path)
    man = json.loads(path.read_text())
    out = []
    for c in man.get("candidates", []):
        if not re.fullmatch(r"pr-[0-9]{1,9}", str(c.get("dir", ""))):
            raise CycleError(f"bad candidate directory {c.get('dir')!r}")
        d = path.parent / c["dir"]
        route = json.loads((d / "route.json").read_text())
        nb = (route.get("notebook") or {})
        f = d / "files" / str(nb.get("path", ""))
        data = f.read_bytes() if NB.path_role(nb.get("path", "")) and f.is_file() and \
            not f.is_symlink() else None
        out.append(dict(c, route=route, bytes=data))
    return man, out


# -- the cycle -------------------------------------------------------------------------------------


def cycle_order(commitment: str, keys: list[str]) -> list[str]:
    """The order in which a task's arms run: a deterministic permutation derived from the task's
    (random, committed) seed commitment, reproducible from the records."""
    return sorted(keys, key=lambda k: hashlib.sha256(
        b"sigaba-learning-cycle-order-v1\x00" + commitment.encode() + b"\x00" +
        k.encode()).digest())


def cycle_mixture(calibrations: list[dict], gens: dict, pol: dict, role: str, profile: dict,
                  ref_sha: str, as_of: float | None) -> dict | None:
    """{kind, mixture, snapshot}: family-balanced over eligible arms of the role's training
    families (with the policy's `exploration_fraction` spread over the arms that still need
    samples), else (nothing eligible yet) `exploration`, uniform over every level of every
    usable generator version of those families; None without any generator."""
    fams = CU.families_for(pol, role, ("training",))
    pool = {k: g for k, g in gens.items() if g["family_id"] in fams}
    arms = CU.aggregate(calibrations, role, profile["profile_id"], ref_sha,
                        pol["curriculum"]["stale_after_days"], as_of)
    snapshot = sorted({rid for k, a in arms.items() if k[:3] in pool for rid in a["record_ids"]})
    mix = CU.freeze_mixture(CU.select(list(pool.values()), arms, pol), pol, fams)
    cells = [(g, level) for _, g in sorted(pool.items()) for level in range(g["levels"])]

    def entry(g, level, w):
        return {"family_id": g["family_id"], "generator_id": g["generator_id"],
                "version": g["version"], "level": level, "weight": [w.numerator, w.denominator]}
    if mix["status"] == "ok":
        # The policy's exploration fraction goes, uniformly, to the arms that still need
        # samples (uncalibrated or stale), so that a generator certified later still enters
        # the curriculum; the rest is the family-balanced mixture over eligible arms.
        need = pol["curriculum"]["min_samples"]
        todo = [(g, level) for g, level in cells
                if (a := arms.get((g["family_id"], g["generator_id"], g["version"], level)))
                is None or a["n"] < need or a["stale"]]
        f = POL.prob(pol["curriculum"]["exploration_fraction"])
        if not todo or f == 0:
            return {"kind": "calibrated", "mixture": mix["mixture"], "snapshot": snapshot}
        out = [dict(m, weight=[(w := Fraction(*m["weight"]) * (1 - f)).numerator,
                               w.denominator]) for m in mix["mixture"]]
        out += [entry(g, level, f / len(todo)) for g, level in todo]
        assert sum(Fraction(*m["weight"]) for m in out) == 1
        return {"kind": "calibrated", "mixture": out, "snapshot": snapshot}
    if not cells:
        return None
    return {"kind": "exploration", "snapshot": snapshot,
            "mixture": [entry(g, level, Fraction(1, len(cells))) for g, level in cells]}


def read_pointer(base: Path, role: str) -> dict | None:
    """`active/<role>.json` on main when it is a valid pointer of the role, else None."""
    p = Path(base) / "active" / f"{role}.json"
    if not p.is_file() or p.is_symlink():
        return None
    try:
        obj = RT.strict_json(p.read_bytes())
    except (UnicodeDecodeError, ValueError):
        return None
    if not isinstance(obj, dict) or schema.check(obj, "active") or obj["role"] != role:
        return None
    return obj


def pointer_problems(base: Path, role: str) -> list[str]:
    """Why `active/<role>.json` on main is not consistent (absent is not a problem)."""
    p = Path(base) / "active" / f"{role}.json"
    if not p.exists():
        return []
    ptr = read_pointer(base, role)
    if ptr is None:
        return [f"active/{role}.json is not a valid pointer of the role"]
    main = canon.sha256_bytes(NB.read_active_file(base, role))
    if ptr["notebook_sha256"] != main:
        return [f"active/{role}.json names {ptr['notebook_sha256']}, but notebooks/{role}.md "
                f"is {main}"]
    return []


def pointer_bytes(ptr: dict) -> bytes:
    return (json.dumps(ptr, indent=1, sort_keys=True, ensure_ascii=False) + "\n").encode()


def run_cycle(*, store: Store, base: Path, pol: dict, candidates: list[dict],
              evaluator: Callable[[str], tuple], pending_roles=(),
              rng: sampling.RandomSource | None = None, clock=time.time,
              as_of: float | None = None) -> dict:
    """One selection cycle over both roles. `evaluator(role)` gives `(provider, note, sampler,
    verifier)` (provider None: the role is `awaiting_evaluator` and nothing is run)."""
    rng = rng or sampling.RandomSource()
    cycle_id = "cycle-" + rng.bytes(16).hex()
    out = {"status": "done", "cycle_id": cycle_id, "roles": {}, "records": [],
           "designations": [], "comments": [], "generation_failures": []}
    for role in NB.ROLES:
        if role in pending_roles:
            out["roles"][role] = {"status": "pending_designation",
                                  "reason": "a designation pull request of the role is open"}
            continue
        provider, note, sampler, verifier = evaluator(role)
        if provider is None:
            out["roles"][role] = {"status": "awaiting_evaluator", "reason": note}
            continue
        res = run_role(store=store, base=base, pol=pol, role=role, cycle_id=cycle_id,
                       candidates=[c for c in candidates if c.get("role") == role],
                       provider=provider, sampler=sampler, verifier=verifier, rng=rng,
                       clock=clock, as_of=as_of)
        out["records"] += res.pop("records")
        out["generation_failures"] += res.pop("generation_failures", [])
        if (dsg := res.pop("designation", None)) is not None:
            out["designations"].append(dsg)
            res["designation"] = dsg["branch"]
        out["comments"] += res.pop("comments", [])
        out["roles"][role] = res
    out["provider_errors"] = EV.provider_errors(out["records"])
    if all(r["status"] == "awaiting_evaluator" for r in out["roles"].values()):
        out["status"] = "awaiting_evaluator"
    return out


def _admitted(c: dict, role: str, inc_sha: str, pol: dict) -> str | None:
    """Why a candidate cannot enter this cycle (it then stays queued), or None."""
    r = c.get("route") or {}
    nb = r.get("notebook") or {}
    if schema.check(r, "route") or r.get("route") != "notebook" or not r.get("ok"):
        return "not an admitted notebook pull request"
    if nb.get("role") != role or c.get("pr") != r.get("pr") or c.get("head") != r.get("revision"):
        return "the route is about another pull request or head"
    data = c.get("bytes")
    if data is None or canon.sha256_bytes(data) != nb["sha256"]:
        return "the candidate bytes are not the ones the route read"
    if nb["incumbent_sha256"] != inc_sha:
        return "routed against another active notebook"
    if NB.problems(data, pol):
        return "the candidate violates the notebook rules"
    return None


def run_role(*, store: Store, base: Path, pol: dict, role: str, cycle_id: str,
             candidates: list[dict], provider, sampler, verifier, rng, clock, as_of) -> dict:
    profile = POL.profile(pol, role)
    cy = POL.cycle(pol)
    incumbent = NB.read_active_file(base, role)
    inc_sha = canon.sha256_bytes(incumbent)
    if A.active(store, role)["active"] != inc_sha:
        return {"status": "stale", "reason": "main and the activation history disagree",
                "records": []}
    gens = EV._gens(store, base, pol, role)
    plan = cycle_mixture(store.read("calibration"), gens, pol, role, profile, inc_sha, as_of)
    if plan is None:
        return {"status": "insufficient_generators", "reason": "no usable certified generator "
                "in the role's training families", "records": []}
    cands, left, seen = [], [], set()
    for c in candidates:
        why = _admitted(c, role, inc_sha, pol)
        if why is None and c["route"]["notebook"]["sha256"] in seen:
            why = "the same bytes as an earlier candidate"
        if why is not None:
            left.append({"pr": c.get("pr"), "reason": why})
            continue
        seen.add(c["route"]["notebook"]["sha256"])
        cands.append(c)
    cands = cands[:cy["max_candidates"]]
    tasks, m = cy["tasks"], len(cands)
    eng = EV.Engine(store, pol, provider, sampler, verifier, rng, clock)
    m_inc = NB.measure(incumbent, pol)
    measures = {c["route"]["notebook"]["sha256"]: NB.measure(c["bytes"], pol) for c in cands}
    arms = [C.arm("incumbent", m_inc)] + [
        C.arm("candidate", measures[c["route"]["notebook"]["sha256"]], c["pr"], c["head"])
        for c in cands]
    excluded = sorted(CU.families_for(pol, role, ("reserved", "future")))
    con = C.freeze(C.build(
        stage="cycle", role=role, scope="fresh_seed", provisional=True, arms=arms,
        mixture=plan["mixture"], excluded_families=excluded, trials_planned=tasks * (1 + m),
        profile=profile, pol=pol, calibration_snapshot=plan["snapshot"],
        cycle={"cycle_id": cycle_id, "tasks": tasks, "candidates": m,
               "bonferroni_m": max(1, m), "curriculum": plan["kind"]}), eng.now(), pol)
    eng.new.append(con)
    # -- the tasks: drawn once, the same for every arm ------------------------------------------
    run_id = "run-" + uuid.UUID(bytes=rng.bytes(16)).hex
    weights = CU.integer_weights(con["mixture"])
    shas = [c["route"]["notebook"]["sha256"] for c in cands]
    notebooks = {"incumbent": incumbent, **{c["route"]["notebook"]["sha256"]: c["bytes"]
                                            for c in cands}}
    inc_trials: list[dict] = []
    cand_trials: dict[str, list[dict]] = {s: [] for s in shas}
    alive = {s: True for s in shas}
    inc_ok, reveal = True, []
    for task in range(tasks):
        mx = con["mixture"][rng.categorical(weights)]
        gen = gens[(mx["family_id"], mx["generator_id"], mx["version"])]
        draw, bits = eng._task(con, gen, mx["level"])
        reveal.append({"pair_id": task, "family_id": mx["family_id"],
                       "generator_id": mx["generator_id"], "version": mx["version"],
                       "level": mx["level"], **draw, "descriptor_bits": bits})
        common = dict(run_id=run_id, con=con, pair_id=task, gen=gen, level=mx["level"],
                      draw=draw, bits=bits, task_index=task)
        if bits is None:            # the task itself failed: nobody can be compared on it
            inc_trials.append(eng.run_arm(arm="incumbent", notebook=incumbent, **common))
            inc_ok = False
            break
        for key in cycle_order(draw["seed_commitment"], ["incumbent"] + shas):
            if key == "incumbent":
                t = eng.run_arm(arm="incumbent", notebook=incumbent, **common)
                inc_trials.append(t)
                if t["outcome"] == "infra_error":
                    inc_ok = False
                    break
            elif alive[key]:
                t = eng.run_arm(arm="candidate", notebook=notebooks[key], **common)
                cand_trials[key].append(t)
                if t["outcome"] == "infra_error":
                    alive[key] = False      # unresolved after the retries: it cannot win
        if not inc_ok:
            break
    eng.seal({"schema": "sigaba.learning.reveal.v1", "contract_id": con["contract_id"],
              "items": reveal})
    # -- comparisons -------------------------------------------------------------------------
    by_task = {t["pair_id"]: t for t in inc_trials}
    rows = []
    for idx, c in enumerate(cands):
        s = c["route"]["notebook"]["sha256"]
        pairs = [(by_task[t["pair_id"]], t) for t in cand_trials[s] if t["pair_id"] in by_task]
        good = [(a, b) for a, b in pairs if "infra_error" not in (a["outcome"], b["outcome"])]
        complete = inc_ok and alive[s] and len(good) == tasks
        counts = stats.paired_counts([(int(a["outcome"] == "solved"),
                                       int(b["outcome"] == "solved")) for a, b in good])
        nb = {"incumbent_bytes": m_inc["bytes"], "incumbent_tokens": m_inc["tokens"],
              "candidate_bytes": measures[s]["bytes"], "candidate_tokens": measures[s]["tokens"],
              "cap_tokens": pol["notebooks"]["max_tokens"],
              "tokenizer": dict(pol["notebooks"]["tokenizer"])}
        verdict, reason, b = DE.comparison_verdict("cycle", counts, tasks, complete, nb, pol,
                                                   "fresh_seed", True, max(1, m))
        if not complete:
            good, counts = [], stats.paired_counts([])
            b = stats.cp_union(0, 0, 0, POL.prob(cy["alpha"]))
        split = EV.by_solver(good)
        comp = eng.seal({
            **({"by_solver": split} if split is not None else {}),
            "schema": "sigaba.learning.comparison.v1", "role": role,
            "contract_id": con["contract_id"], "stage": "cycle", "scope": "fresh_seed",
            "provisional": True, "incumbent_sha256": inc_sha, "candidate_sha256": s,
            "pr": c["pr"], "head": c["head"],
            "pair_refs": [[a["record_id"], b2["record_id"]] for a, b2 in good], **counts,
            "delta_hat": b["delta_hat"], "lower_bound": b["lower_bound"],
            "method": stats.METHOD, "alpha": cy["alpha"], "delta_ni": cy["delta_ni"],
            "family_size": max(1, m), "notebook": nb,
            "usage": {"incumbent": EV.sum_usage([a["usage"] for a, _ in pairs]),
                      "candidate": EV.sum_usage([t["usage"] for t in cand_trials[s]])},
            "verdict": verdict, "reason": reason[:4000], "policy_id": pol["policy_id"],
            "epoch_id": pol["epoch"]["id"], "anchor_epoch": None})
        rows.append((idx, c, comp))
    passing = [(idx, c, comp) for idx, c, comp in rows if comp["verdict"] in A.PASSING]
    win = min(passing, key=lambda r: (-r[2]["lower_bound"],
                                      measures[r[2]["candidate_sha256"]]["tokens"],
                                      measures[r[2]["candidate_sha256"]]["bytes"], r[0]),
              default=None)
    # -- calibration from the incumbent's trials, and the next curriculum ----------------------
    t_now = clock() if as_of is None else as_of
    cals = EV.calibration_rows(eng, store, gens, pol, role, profile, inc_sha, con, inc_trials,
                               t_now)
    post_sha = win[2]["candidate_sha256"] if win else inc_sha
    nxt = cycle_mixture(store.read("calibration") + cals, gens, pol, role, profile, post_sha,
                        t_now)
    curriculum = {"kind": nxt["kind"], "mixture": nxt["mixture"]}
    old = read_pointer(base, role)
    changed = old is None or old["curriculum"] != curriculum
    pointer = None
    if win or changed:
        carried = old["comparison_ids"] if old and old["notebook_sha256"] == inc_sha else []
        pointer = {"schema": "sigaba.learning.active.v1", "role": role,
                   "notebook_sha256": post_sha, "curriculum": curriculum,
                   "contract_ids": [con["contract_id"]],
                   "comparison_ids": [win[2]["record_id"]] if win else carried[-64:],
                   "epoch_id": pol["epoch"]["id"], "policy_id": pol["policy_id"],
                   "updated_at": eng.now()}
        if probs := schema.check(pointer, "active"):
            raise CycleError("the pointer does not match its schema: " + "; ".join(probs))
    status = "infra_error" if not inc_ok else ("selection" if m else "calibration_only")
    summary = [{"pr": c["pr"], "head": c["head"], "sha256": comp["candidate_sha256"],
                "comparison_id": comp["record_id"], "verdict": comp["verdict"],
                "lower_bound": comp["lower_bound"]} for _, c, comp in rows]
    winner = None if win is None else {"pr": win[1]["pr"], "head": win[1]["head"],
                                       "sha256": win[2]["candidate_sha256"],
                                       "comparison_id": win[2]["record_id"]}
    rec = eng.seal({
        "schema": "sigaba.learning.cycle.v1", "cycle_id": cycle_id, "role": role,
        "status": status, "contract_id": con["contract_id"], "incumbent_sha256": inc_sha,
        "candidates": summary, "winner": winner, "curriculum": curriculum,
        "curriculum_changed": changed, "calibration_ids": [r["record_id"] for r in cals],
        "pointer": pointer, "pointer_sha256": canon.digest(pointer) if pointer else None,
        "reason": ("the incumbent's trials hit an unresolved infrastructure error; no winner"
                   if not inc_ok else f"{len(passing)} of {m} candidate(s) passed"),
        "policy_id": pol["policy_id"], "epoch_id": pol["epoch"]["id"]})
    res = {"status": status, "contract_id": con["contract_id"], "cycle_record": rec["record_id"],
           "trials": len([r for r in eng.new if r["schema"] == "sigaba.learning.trial.v1"]),
           "candidates": summary, "winner": winner, "left_queued": left,
           "curriculum": plan["kind"], "next_curriculum": nxt["kind"],
           "curriculum_changed": changed, "records": eng.new,
           "generation_failures": eng.generation_failures, "comments": []}
    if pointer is not None:
        files = {f"active/{role}.json": pointer_bytes(pointer)}
        if win:
            files[NB.PATHS[role]] = win[1]["bytes"]
        res["designation"] = {
            "role": role, "branch": f"learning/designation/{role}/{cycle_id[6:18]}",
            "title": f"Learning: designate the {role} " +
                     ("notebook of #%d" % win[1]["pr"] if win else "curriculum") +
                     f" ({cycle_id[:18]})",
            "body": designation_body(role, rec, win, cy),
            "winner_pr": win[1]["pr"] if win else None, "files": files}
    for idx, c, comp in rows:
        res["comments"].append({"pr": c["pr"], "head": c["head"], "role": role,
                                "winner": bool(win and win[0] == idx), "close": True,
                                "body": candidate_comment(rec, comp, win is not None and
                                                          win[0] == idx, m)})
    return res


def _lb(comp: dict) -> str:
    return "n/a" if comp["lower_bound"] is None else f"{comp['lower_bound']:.4f}"


def candidate_comment(rec: dict, comp: dict, won: bool, m: int) -> str:
    lines = [f"### Selection cycle `{rec['cycle_id']}`: `{comp['verdict']}`", "",
             f"- Tasks: {comp['n']} shared with the active notebook and {m - 1} other "
             f"candidate(s); wins {comp['w']}, losses {comp['l']}, LB {_lb(comp)} "
             f"({comp['method']}, alpha {comp['alpha']} / {comp.get('family_size', 1)})",
             f"- Reason: {comp['reason']}",
             f"- Cycle contract: `{comp['contract_id']}`; comparison `{comp['record_id']}`", ""]
    if won:
        lines.append(f"This notebook won the cycle. It reaches main through the designation pull "
                     f"request {PLACEHOLDER}, merged automatically; this pull request is closed.")
    else:
        lines.append("Not selected in this cycle, so this pull request is closed. With only a "
                     "few shared tasks per cycle, only large improvements are detected; improve "
                     "the notebook and open a new pull request to enter a later cycle.")
    return "\n".join(lines)


def designation_body(role: str, rec: dict, win, cy: dict) -> str:
    lines = [f"Automatic designation from selection cycle `{rec['cycle_id']}` (role `{role}`).",
             "", f"- Cycle contract: `{rec['contract_id']}`; cycle record `{rec['record_id']}`",
             f"- Pointer digest: `{rec['pointer_sha256']}`",
             f"- Curriculum: {rec['curriculum']['kind']}, "
             f"{len(rec['curriculum']['mixture'])} arm(s)"]
    if win:
        comp = win[2]
        lines += [f"- Winner: #{win[1]['pr']} (`{comp['candidate_sha256']}`), "
                  f"`{comp['verdict']}`, LB {_lb(comp)} at alpha {cy['alpha']} / "
                  f"{comp['family_size']}"]
    else:
        lines.append("- Notebook: unchanged (curriculum update)")
    lines += ["", "`learning-decide` checks this pull request against the trusted records on "
              "`learning-records`; the merge queue merges it when every check passes."]
    return "\n".join(lines)


# -- applying a cycle's actions (the gate's App, main only) ---------------------------------------


def write_actions(res: dict, out: Path) -> dict:
    """Write the designation files and `actions.json` (the artifact the `designate` job reads)."""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    acts = {"cycle_id": res["cycle_id"], "designations": [], "comments": res["comments"]}
    for d in res["designations"]:
        files = {}
        for path, data in d["files"].items():
            dst = out / "designations" / d["role"] / path
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
            files[path] = f"designations/{d['role']}/{path}"
        acts["designations"].append({k: v for k, v in d.items() if k != "files"} |
                                    {"files": files})
    (out / "actions.json").write_text(json.dumps(acts, indent=1, sort_keys=True) + "\n")
    return acts


def _allowed(role: str) -> set[str]:
    return {f"active/{role}.json", NB.PATHS[role]}


def apply_actions(gh, repo: str, root: Path, run=subprocess.run) -> dict:
    """Open the designation pull requests (commits made through the API, so the App is their
    author), enable auto-merge on them, then comment on and close every evaluated candidate."""
    root = Path(root)
    acts = json.loads((root / "actions.json").read_text())
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo or ""):
        raise CycleError("bad repository")
    report = {"designations": [], "comments": []}
    urls: dict[str, str] = {}
    if acts.get("designations"):
        main = gh.get(f"/repos/{repo}/git/ref/heads/main")["object"]["sha"]
        tree = gh.get(f"/repos/{repo}/git/commits/{main}")["tree"]["sha"]
    for d in acts.get("designations", []):
        role = d.get("role")
        if role not in NB.ROLES or not BRANCH.fullmatch(str(d.get("branch"))) or \
                not d["branch"].startswith(f"learning/designation/{role}/") or \
                f"active/{role}.json" not in d.get("files", {}) or \
                set(d["files"]) - _allowed(role):
            raise CycleError(f"a malformed designation: {str(d)[:300]}")
        entries = []
        for path, src in sorted(d["files"].items()):
            if src != f"designations/{role}/{path}":
                raise CycleError("a designation file outside its directory")
            data = (root / src).read_bytes()
            blob = gh.request("POST", f"/repos/{repo}/git/blobs",
                              {"content": base64.b64encode(data).decode(), "encoding": "base64"})
            entries.append({"path": path, "mode": "100644", "type": "blob", "sha": blob["sha"]})
        t = gh.request("POST", f"/repos/{repo}/git/trees", {"base_tree": tree, "tree": entries})
        c = gh.request("POST", f"/repos/{repo}/git/commits",
                       {"message": str(d["title"])[:200], "tree": t["sha"], "parents": [main]})
        gh.request("POST", f"/repos/{repo}/git/refs",
                   {"ref": f"refs/heads/{d['branch']}", "sha": c["sha"]})
        pr = gh.request("POST", f"/repos/{repo}/pulls",
                        {"title": str(d["title"])[:200], "head": d["branch"], "base": "main",
                         "body": str(d["body"])[:60000]})
        r = run(["gh", "pr", "merge", str(int(pr["number"])), "-R", repo, "--auto", "--squash",
                 "--match-head-commit", c["sha"]], check=False)
        urls[role] = pr["html_url"]
        report["designations"].append({"role": role, "pr": pr["number"], "head": c["sha"],
                                       "automerge": getattr(r, "returncode", 1) == 0})
    for cm in acts.get("comments", []):
        n, role = int(cm["pr"]), cm.get("role")
        pr = gh.get(f"/repos/{repo}/pulls/{n}")
        if pr.get("state") != "open":
            report["comments"].append({"pr": n, "action": "skipped (not open)"})
            continue
        body = str(cm["body"])
        moved = pr["head"]["sha"] != cm["head"]
        close = bool(cm.get("close")) and not moved
        if cm.get("winner"):
            if role in urls:
                body = body.replace(PLACEHOLDER, urls[role])
            else:
                body = body.replace(PLACEHOLDER, "(could not be opened)") + \
                    "\n\nThe designation pull request could not be opened, so this pull " \
                    "request stays open and queued."
                close = False
        if moved:
            body += ("\n\nThis pull request has new commits since the evaluated head "
                     f"`{cm['head']}`; it stays open and queued for a later cycle.")
        gh.request("POST", f"/repos/{repo}/issues/{n}/comments", {"body": body[:60000]})
        if close:
            gh.request("PATCH", f"/repos/{repo}/pulls/{n}", {"state": "closed"})
        report["comments"].append({"pr": n, "action": "commented and closed" if close
                                   else "commented"})
    return report
