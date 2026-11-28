"""Evaluation contracts (`sigaba.learning.contract.v1`, spec section 8.1).

A contract is frozen before any seed is drawn: role, stage, evidence scope, both arms' exact
notebook bytes (by hash and size), the mixture with exact weights, the excluded families, the
planned number of trials, the full profile, the policy (id and digest), the epoch, the calibration
snapshot, the RNG and commitment scheme, the verifier, the score rule and the statistics. Its
`contract_id` is the digest of all of that (no result field, no timestamp), so the same frozen
inputs give the same id and any change gives a new one.
"""

from __future__ import annotations

from . import policy as POL, records, sampling, stats

STAGES = ("calibration", "screen", "confirm", "anchor", "transfer", "cycle")


def common(pol: dict, dag_snapshot: str | None = None) -> dict:
    e = pol["epoch"]
    return {"core_revision": e["core_revision"], "dag_snapshot": dag_snapshot or e["dag_snapshot"],
            "environment_id": e["environment_id"]}


def arm(name: str, measure: dict, pr: int | None = None, head: str | None = None) -> dict:
    return {"arm": name, "notebook_sha256": measure["sha256"], "notebook_bytes": measure["bytes"],
            "notebook_tokens": measure["tokens"], "pr": pr, "head": head}


def build(*, stage: str, role: str, scope: str, provisional: bool, arms: list[dict],
          mixture: list[dict], excluded_families: list[str], trials_planned: int, profile: dict,
          pol: dict, calibration_snapshot: list[str], cycle: dict | None = None) -> dict:
    """The contract body. A `cycle` contract (one role's share of a selection cycle) carries
    `cycle` (`cycle_id`, `tasks`, `candidates`, `bonferroni_m`, `curriculum`), lists the
    incumbent and every candidate in `arms`, and takes its statistics from the policy's
    `cycle` settings instead of `promotion`. With a profile naming solvers, `solvers` fixes the
    assignment of task i to `solvers[i mod len]` (`evaluate.solver_for`)."""
    if stage not in STAGES:
        raise ValueError(f"unknown stage {stage}")
    if (stage == "cycle") != (cycle is not None):
        raise ValueError("a cycle contract, and only it, carries `cycle`")
    if stage != "cycle" and len(arms) > 2:
        raise ValueError("only a cycle contract has more than two arms")
    pr = POL.cycle(pol) if stage == "cycle" else pol["promotion"]
    extra = {"cycle": dict(cycle)} if cycle is not None else {}
    # The task -> solver assignment, fixed before any model runs: task i goes to
    # solvers[i mod len] for every arm (absent when the profile names no solver).
    if names := POL.solvers(profile):
        if len(set(names)) != len(names) or len(names) > 8:
            raise ValueError("a profile's solvers must be distinct (at most 8)")
        extra["solvers"] = names
    return {**extra, "schema": "sigaba.learning.contract.v1", "stage": stage, "role": role,
            "scope": scope, "provisional": provisional, "arms": arms, "mixture": mixture,
            "excluded_families": sorted(set(excluded_families)),
            "trials_planned": trials_planned, "profile": profile,
            "policy_id": pol["policy_id"], "policy_sha256": POL.sha256(pol),
            "epoch_id": pol["epoch"]["id"],
            "calibration_snapshot": sorted(set(calibration_snapshot)),
            "rng": {"source": "os.urandom", "algorithm": sampling.ALGORITHM},
            "seed_commitment_scheme": sampling.SCHEME,
            "verifier": {"core_revision": pol["epoch"]["core_revision"],
                         "environment_id": pol["epoch"]["environment_id"]},
            "score_rule": "binary-v1",
            "statistics": {"method": stats.METHOD, "alpha": pr["alpha"],
                           "delta_ni": pr["delta_ni"]}}


def freeze(c: dict, created_at: str, pol: dict, dag_snapshot: str | None = None) -> dict:
    return records.stamp(c, created_at, common(pol, dag_snapshot))
