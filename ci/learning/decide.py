"""Verdicts: notebook comparisons (spec 8.6, 9.1) and the learning pull request check.

Comparison verdicts (method `cp-union-v1`, `LB = CP_lower(w,n,a/2) - CP_upper(l,n,a/2)`):

* incomplete (fewer complete pairs than planned, or an unresolved infrastructure error):
  `infra_error`, never promotable;
* candidate over the cap: `fail`;
* screen (no formal claim): promising when the paired difference is strictly positive, or the
  note is strictly shorter and `delta_hat >= -delta_NI` -> `inconclusive` / `screen_promising`
  (confirmation follows); otherwise `fail` / `screen_not_promising`;
* confirm / anchor: `pass_performance` when `LB > 0`; `pass_compression` when the note is
  strictly shorter (tokens, else bytes) and `LB >= -delta_NI`; otherwise `fail` when the matching
  upper bound shows it is not better (`UB <= 0`, or for a shorter note `UB < -delta_NI`), else
  `inconclusive`. A longer or equal note is never promoted on a tie;
* a passing confirm verdict whose evidence is provisional within-family (`fresh_seed`) becomes
  `inconclusive` unless the policy authorizes provisional activation.

The pull request check (`decide`):

* generator: passes when certified; `automerge` is set when the author is a writer or on
  `meta/trusted.json`'s `automerge` list (the gate's rule), and the workflow's `merge` job then
  queues it with the gate's App token; otherwise `learning:needs-maintainer`;
* notebook: always fails with `learning:queued`: a notebook pull request is a candidate of the
  next periodic selection cycle (`cycle.py`), which comments its result and closes it; it is
  never merged by hand;
* designation (the gate App's pull request from a cycle): passes only when the pointer equals
  the one a trusted cycle record names, the notebook bytes (if any) are the winner of a valid
  passing `cycle` comparison against the current active notebook, and the policy and epoch are
  unchanged.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from . import activation as A, canon, contract as C, policy as POL, records as RS, sampling, \
    schema, stats
from .records import Store

LABELS = ("learning:not-accepted", "learning:rejected", "learning:needs-maintainer",
          "learning:awaiting-evaluator", "learning:inconclusive", "learning:queued",
          "learning:designation")


def shorter(nb: dict) -> bool:
    ct, it = nb.get("candidate_tokens"), nb.get("incumbent_tokens")
    if ct is not None and it is not None:
        return ct < it
    return nb["candidate_bytes"] < nb["incumbent_bytes"]


def comparison_verdict(stage: str, counts: dict, planned: int, complete: bool, nb: dict,
                       pol: dict, scope: str, provisional: bool, family_size: int = 1) \
        -> tuple[str, str, dict]:
    """(verdict, reason, bounds). A `cycle` comparison uses the policy's `cycle` alpha and
    delta_NI, the bound at `alpha / family_size` (Bonferroni over the candidates of the role
    in that cycle), and otherwise the confirm rules."""
    pr = pol["promotion"]
    if stage == "cycle":
        cy = POL.cycle(pol)
        alpha, delta = POL.prob(cy["alpha"]) / max(1, family_size), POL.prob(cy["delta_ni"])
    else:
        alpha, delta = POL.prob(pr["alpha"]), POL.prob(pr["delta_ni"])
    n = counts["n"]
    bounds = stats.cp_union(counts["w"], counts["l"], n, alpha)
    if not complete or n != planned:
        return "infra_error", (f"incomplete: {n} of {planned} planned complete pairs; not "
                               "promotable"), bounds
    if nb["candidate_tokens"] is not None and nb["candidate_tokens"] > nb["cap_tokens"]:
        return "fail", "the candidate is over the notebook cap", bounds
    short = shorter(nb)
    if stage == "screen":
        d = Fraction(counts["w"] - counts["l"], n)
        if d > 0 or (short and d >= -delta):
            return "inconclusive", "screen_promising: continue to an independent confirmation", \
                bounds
        return "fail", "screen_not_promising", bounds
    lb, ub = bounds["lower_bound"], bounds["upper_bound"]
    if lb > 0:
        v, why = "pass_performance", f"LB = {lb:.4f} > 0"
    elif short and lb >= -float(delta):
        v, why = "pass_compression", f"strictly shorter and LB = {lb:.4f} >= -{float(delta)}"
    elif (short and ub < -float(delta)) or (not short and ub <= 0):
        return "fail", f"not better: LB = {lb:.4f}, UB = {ub:.4f}", bounds
    else:
        return "inconclusive", (f"LB = {lb:.4f}, UB = {ub:.4f}" +
                                ("" if short else "; a note that is not shorter needs LB > 0")), \
            bounds
    if stage in ("confirm", "cycle") and provisional and not pr["provisional_within_family"]:
        return "inconclusive", (why + "; the evidence is within-family (fresh_seed) and the "
                                "policy does not authorize provisional activation"), bounds
    if stage == "anchor":
        why += " (anchor assessment: never activates)"
    return v, why, bounds


def confirm_scope(pol: dict, role: str, reserved_pool_ok: bool) -> tuple[str, bool] | str:
    """(scope, provisional) of the confirmation, or why there is none."""
    if reserved_pool_ok:
        return "family_disjoint", False
    groups = {f["group"] for f in pol["families"] if f["role"] == role}
    if pol["promotion"]["require_family_disjoint"] and len(groups) >= 3:
        return ("at least three independent families exist, so the policy must reserve one for "
                "family-disjoint confirmation")
    if pol["promotion"]["provisional_within_family"]:
        return "fresh_seed", True
    return ("no family-disjoint confirmation pool, and the policy does not authorize provisional "
            "within-family activation: the candidate stays inconclusive")


# -- the pull request check ------------------------------------------------------------------------


def _decision(conclusion: str, labels: list[str], comment: str, records=(), quiet=False,
              **extra) -> dict:
    return {"conclusion": conclusion, "automerge": False, "labels": labels,
            "comment": comment[:60000], "records": list(records), "quiet": quiet, **extra}


def label_changes(current: list[str], wanted: list[str]) -> list[tuple[str, str]]:
    ops = [("add", l) for l in wanted if l not in current]
    ops += [("remove", l) for l in current if l in LABELS and l not in wanted]
    return ops


def decide(route: dict, *, certify: dict | None = None, exit_code: int | None = None,
           env: str | None = None, store: Store | None = None, base: Path | None = None,
           base_sha: str | None = None, created_at: str | None = None) -> dict:
    if schema.check(route, "route"):
        return _decision("failure", ["learning:rejected"],
                         "### Learning check\n\nThe precheck's output is not usable.")
    r = route["route"]
    if r == "skipped":
        return _decision("neutral", [], "Draft: the learning check runs when it is ready.",
                         quiet=True)
    if not route["accepted"]:
        return _decision("failure", ["learning:not-accepted"], "### Not accepted\n\n" +
                         "\n".join(f"- {p}" for p in route["problems"]))
    if r == "rejected":
        return _decision("failure", ["learning:rejected"], "### Learning precheck failed\n\n" +
                         "\n".join(f"- {p}" for p in route["problems"][:100]))
    if r == "math":
        return _decision("success", [], "Mathematical nodes only: the gate decides.", quiet=True)
    if r == "generator":
        return decide_generator(route, certify, exit_code, env, base, base_sha, created_at)
    if r == "designation":
        return decide_designation(route, store, base)
    return decide_notebook(route, store, base)


def automerge_author(base: Path | None, route: dict) -> bool:
    """The gate's rule (`dag_tools.precheck`): a writer in `collaborators` mode, or a login on
    `meta/trusted.json`'s `automerge` list."""
    if base is None:
        return False
    p = Path(base) / "meta" / "trusted.json"
    try:
        trusted = json.loads(p.read_text()) if p.exists() else {}
    except (OSError, json.JSONDecodeError):
        return False
    from .route import WRITERS
    writer = trusted.get("mode") == "collaborators" and route.get("permission") in WRITERS
    return bool(writer or route.get("author") in trusted.get("automerge", []))


def decide_generator(route: dict, result: dict | None, exit_code: int | None, env: str | None,
                     base: Path | None, base_sha: str | None, created_at: str | None) -> dict:
    g = route["generator"]
    gid = f"{g['role']}/{g['family_id']}/{g['generator_id']}/v{g['version']:04d}"
    bad = []
    if result is None:
        bad.append("the certifier produced no result")
    elif probs := schema.check(result, "certify-result"):
        bad.append("the certifier's result does not have the expected shape: " +
                   "; ".join(probs[:10]))
    else:
        if exit_code not in (0, 1):
            bad.append(f"the certifier exited with {exit_code}")
        if result["revision"] != route["revision"]:
            bad.append(f"the result is about {result['revision']}, not {route['revision']}")
        if env is not None and result["env"] != env:
            bad.append(f"the result is about environment {result['env']}, not {env}")
        if result["generator"] != {k: g[k] for k in ("role", "family_id", "generator_id",
                                                      "version")}:
            bad.append("the result is about another generator")
        if result["files"] != g["files"]:
            bad.append("the result's file hashes are not the precheck's")
        ok = (not result["problems"] and result["build"]["ok"] and
              result["lean_result"]["verdict"] == "verified" and result["smoke"] and
              all(s["status"] == "ok" for s in result["smoke"]))
        if ok != (result["status"] == "certified") or (exit_code == 0) != ok:
            bad.append("the result's status contradicts its contents or the exit status")
        levels = {s["level"] for s in result["smoke"] if s["status"] == "ok"}
        if ok and levels != set(range(g["levels"])):
            bad.append("the smoke test does not cover every level")
        ctx = _smoke_ctx(g, route["revision"])
        if [(i["seed_commitment"], i["level"]) for i in result["reveal"]] != \
                [(s["seed_commitment"], s["level"]) for s in result["smoke"]] or \
                not all(sampling.verify_reveal(ctx, i) for i in result["reveal"]):
            bad.append("the smoke seeds do not match their commitments")
    if bad:
        return _decision("failure", [], f"### Generator `{gid}`: the certifier's result is not "
                         "usable\n\n" + "\n".join(f"- {p}" for p in bad))
    certified = result["status"] == "certified"
    pol = POL.load_base(base) if base is not None else None
    records = []
    if pol is not None and created_at is not None:
        reason = "universal certificate checked; smoke samples ok" if certified else \
            "; ".join(result["lean_result"]["problems"][:5] + result["problems"][:5])[:4000] \
            or "rejected"
        cert = {"schema": "sigaba.learning.certification.v1", "role": g["role"],
                "family_id": g["family_id"], "family_revision": g["family_revision"],
                "generator_id": g["generator_id"], "version": g["version"], "path": g["dir"],
                "pr": route["pr"], "head": route["revision"], "author": route["author"],
                "files": g["files"], "seed_bits": g["seed_bits"], "levels": g["levels"],
                "entropy_bits": g["entropy_bits"] if certified else 0,
                "required_bits": g["entropy_bits"], "equivalence": None,
                "certificate_decl": g["certificate_decl"], "generate_decl": g["generate_decl"],
                "lean_result": result["lean_result"], "smoke": result["smoke"],
                "status": "certified" if certified else "rejected", "reason": reason,
                "source_refs": g["source_refs"], "bootstrap": g["bootstrap"]}
        cert = RS.stamp(cert, created_at, C.common(pol, base_sha))
        rev = RS.stamp({"schema": "sigaba.learning.reveal.v1", "contract_id": cert["record_id"],
                        "items": result["reveal"]}, created_at, C.common(pol, base_sha))
        records = [cert, rev]
    lines = [f"### Generator `{gid}`: " + ("certified" if certified else "rejected"), "",
             f"- Lean check: `{result['lean_result']['verdict']}` (L = {g['levels']}, "
             f"k = {g['seed_bits']}, required h = {g['entropy_bits']} bits from the family "
             "policy)",
             f"- Smoke samples: {sum(1 for s in result['smoke'] if s['status'] == 'ok')} ok of "
             f"{len(result['smoke'])} (runtime sanity only; never a source of entropy)"]
    lines += [f"- {p}" for p in (result["lean_result"]["problems"] + result["problems"])[:50]]
    automerge = certified and automerge_author(base, route)
    if certified and automerge:
        lines.append(f"\nCertified. @{route['author']} may merge automatically (a writer or on "
                     "the automerge list): the gate's App queues this commit for the merge "
                     "queue.")
    elif certified:
        lines.append(f"\nCertified. @{route['author']} is not on the automerge list, so a "
                     "maintainer reviews and merges it.")
    labels = ([] if automerge else ["learning:needs-maintainer"]) if certified \
        else ["learning:rejected"]
    out = _decision("success" if certified else "failure", labels, "\n".join(lines), records)
    out["automerge"] = automerge
    return out


def _smoke_ctx(g: dict, revision: str | None) -> str:
    from .certify import smoke_context
    return smoke_context(g, revision)


def decide_notebook(route: dict, store: Store | None, base: Path | None) -> dict:
    """A notebook pull request is a candidate only: it is queued for the next selection cycle
    and this check fails, so that it is never merged by hand (the cycle's designation pull
    request brings a winner to main)."""
    nb = route["notebook"]
    size = (f"{nb['bytes']} bytes, {nb['tokens']} tokens ({nb['tokenizer']['kind']} proxy); "
            f"active notebook {nb['incumbent_bytes']} bytes, {nb['incumbent_tokens']} tokens")
    return _decision("failure", ["learning:queued"], "\n".join([
        f"### Notebook `{nb['path']}`: queued for the next selection cycle", "",
        f"- Candidate: `{nb['sha256']}`", f"- Size: {size}", "",
        "Notebook pull requests are candidates only, and this check stays failing so that "
        "nobody merges one by hand. The periodic selection cycle (every 5 hours) evaluates the "
        "ready candidates first-come against the active notebook on the same fresh tasks, "
        "comments the result here and closes this pull request; a winner reaches main through "
        "the cycle's designation pull request. Pushing new commits keeps the pull request in "
        "the queue (its head is re-read by the cycle)."]))


def _cycle_record(store: Store, role: str, digest: str) -> dict | None:
    return next((c for c in reversed(store.read("cycle"))
                 if c["role"] == role and c["pointer_sha256"] == digest), None)


def decide_designation(route: dict, store: Store | None, base: Path | None) -> dict:
    d = route["designation"]
    role = d["role"]
    head = f"### Designation of `{role}`"

    def fail(why: str) -> dict:
        return _decision("failure", ["learning:rejected"], f"{head}: not valid\n\n- {why}\n\n"
                         "A designation pull request must say exactly what the trusted cycle "
                         "records say; it is never repaired by hand.")
    try:
        pol = POL.load_base(base)
        state = A.active(store, role)
        cyc = _cycle_record(store, role, d["active_sha256"])
        contracts = {c["contract_id"]: c for c in store.read("contract")}
    except (POL.PolicyError, A.ActivationError, RS.RecordError, TypeError) as e:
        return fail(f"the learning state is not usable: {e}")
    ptr = d["active"]
    if state["active"] != d["incumbent_sha256"]:
        return fail(f"the notebook on main ({d['incumbent_sha256']}) is not the replayed active "
                    f"notebook ({state['active']})")
    if cyc is None or cyc["pointer"] is None or canon.digest(cyc["pointer"]) != \
            d["active_sha256"]:
        return fail(f"no cycle record names this pointer (canonical digest "
                    f"{d['active_sha256']})")
    if (ptr["policy_id"], ptr["epoch_id"], cyc["policy_id"], cyc["epoch_id"]) != \
            (pol["policy_id"], pol["epoch"]["id"]) * 2:
        return fail("stale: the learning policy or the evaluation epoch changed since the cycle")
    con = contracts.get(cyc["contract_id"])
    if con is None or con["stage"] != "cycle" or con["policy_sha256"] != POL.sha256(pol):
        return fail("the cycle's contract is not recorded, or the policy changed since")
    if cyc["incumbent_sha256"] != state["active"]:
        return fail("stale: the active notebook changed since the cycle (its incumbent "
                    f"{cyc['incumbent_sha256']} is no longer active)")
    nb, win = d["notebook"], cyc["winner"]
    lines = [f"{head}: valid", "", f"- Cycle: `{cyc['cycle_id']}`, contract "
             f"`{cyc['contract_id']}`",
             f"- Curriculum: {ptr['curriculum']['kind']}, "
             f"{len(ptr['curriculum']['mixture'])} arm(s)"]
    if win is None:
        if nb is not None:
            return fail("the cycle had no winner, but the pull request changes the notebook")
        if ptr["notebook_sha256"] != state["active"]:
            return fail("the pointer names another notebook than the active one")
        lines.append("- Notebook: unchanged (curriculum update only)")
    else:
        if nb is None:
            return fail("the cycle's winner is not in the pull request")
        if not nb["sha256"] == win["sha256"] == ptr["notebook_sha256"]:
            return fail(f"the notebook bytes ({nb['sha256']}) are not the cycle's winner "
                        f"({win['sha256']})")
        comp = next((c for c in store.read("comparison")
                     if c["record_id"] == win["comparison_id"]), None)
        if comp is None or comp["stage"] != "cycle" or comp["contract_id"] != cyc["contract_id"]:
            return fail("the winner's cycle comparison is not recorded")
        ok, why = A.verdict_status(store, comp, pol, nb["sha256"], state["active"], None)
        if not ok:
            return fail(f"the winner's comparison is not valid: {why}")
        lines += [f"- Winner: #{win['pr']} `{nb['sha256']}`: `{comp['verdict']}`, "
                  f"n = {comp['n']}, w = {comp['w']}, l = {comp['l']}, LB = "
                  f"{comp['lower_bound']:.4f} (alpha {comp['alpha']} / "
                  f"{comp.get('family_size', 1)})",
                  f"- Comparison: `{comp['record_id']}`"]
    lines += ["", "Merged automatically by the merge queue (the maintainer-approved selection "
              "cycle); the activation re-checks the incumbent (compare-and-swap)."]
    return _decision("success", ["learning:designation"], "\n".join(lines),
                     cycle_id=cyc["cycle_id"])


def load_json(path: Path | None) -> dict | None:
    if path is None:
        return None
    try:
        return json.loads(Path(path).read_text())
    except (OSError, json.JSONDecodeError):
        return None


def read_exit(path: Path | None) -> int | None:
    if path is None:
        return None
    try:
        return int(Path(path).read_text().strip())
    except (OSError, ValueError):
        return None

