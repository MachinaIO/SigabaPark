# Learning records (contract v1)

The records of the certified curriculum and notebook learning extension (core specification
"SigabaNeo: Certified Curriculum and Collective Research Learning", section 10.2). Every record is
one JSON object; the JSON Schemas in `ci/learning/schemas/` are the authority and this file
describes them. All records are produced by the trusted CI code in `ci/learning/` (or by a
maintainer's authorized evaluator run of that same code), never taken from pull request text.

## Conventions

- Canonical JSON: UTF-8, object keys sorted, separators `,` and `:` (no whitespace), integers only
  where a count is meant, no NaN/Infinity. Floats are allowed only in derived statistics fields
  (`p_hat`, `ci_low`, ...) and are written with Python's `repr` of a finite float.
- Digests are `sha256:<64 hex>` of the canonical JSON or of the exact bytes named.
- `record_id` = `sha256:` of the canonical JSON of the record **without** `record_id`,
  `created_at` and `generated_at`.
- Timestamps: ISO 8601 UTC with `Z` (`2026-11-28T12:00:00Z`).
- Git revisions: full 40-hex SHAs. Lean names: fully qualified.
- `role` is `design` or `cryptanalysis`. `adversary_model` is always `classical`.
- Common fields of every stored record: `schema`, `record_id`, `created_at`, `core_revision`,
  `dag_snapshot` (DAG commit), `environment_id` (from `env/environments.json`).

## Storage

Branch `learning-records` (protected; only the `learning` workflow's trusted jobs and maintainers
write it), one JSONL file per kind, append-only:

```
certifications.jsonl   sigaba.learning.certification.v1
calibrations.jsonl     sigaba.learning.calibration.v1
contracts.jsonl        sigaba.learning.contract.v1
trials.jsonl           sigaba.learning.trial.v1
comparisons.jsonl      sigaba.learning.comparison.v1
activations.jsonl      sigaba.learning.activation.v1
reveals.jsonl          sigaba.learning.reveal.v1      (seeds and descriptors after a comparison ends)
cycles.jsonl           sigaba.learning.cycle.v1       (one per role per selection cycle)
```

The generated report goes to the branch `learning-report` (never `main`).

## Contributor files on `main`

- `generators/<role>/<family_id>/<generator_id>/v<NNNN>/manifest.json` (`sigaba.generator.v1`),
  `Generate.lean`, `Certificate.lean`. Identifiers match `[a-z0-9][a-z0-9-]{0,62}`; versions are
  4 digits starting at `v0001`; versions are immutable (added only).
- `notebooks/design.md`, `notebooks/cryptanalysis.md`: the role notebooks (UTF-8 Markdown).
  Contributors propose one by pull request; it is a candidate of the selection cycle and reaches
  `main` only through a designation pull request.
- `active/design.json`, `active/cryptanalysis.json` (`sigaba.learning.active.v1`): the current-best
  pointers. Changed only by the selection cycle's designation pull requests, which the gate's
  GitHub App opens (`route` admits exactly the policy's `cycle.app_login` for them, and nobody
  else may change `active/`).
- `meta/learning.json` (`sigaba.learning.policy.v1`): maintainers only.

### `sigaba.generator.v1` (manifest, contributor-supplied, validated)

`schema`, `role`, `family_id`, `family_revision` (`sha256:` of the family adapter source as
pinned by policy), `generator_id`, `version` (int >= 1, equal to the directory's), `parent`
(`null` or `{"generator_id", "version"}`), `seed_bits` (int), `levels` (int, number of levels
L, 1..policy max), `generate_decl`, `certificate_decl` (Lean names; the certificate's type must be
`SigabaNeo.Benchmark.Certified <family> L k h <generate>`), `source_refs` (non-empty list of
`{"node_id": "theorem:..|definition:..|solution:..", "commit": 40-hex, "content_sha256":
"sha256:.."}`; bootstrap generators instead set `bootstrap: {"approved_by": login, "provenance":
text}` which only a maintainer-approved policy entry can accept), `description` (<= 2000 chars).
The required entropy `h` is **not** in the manifest: it comes from the family's policy entry.

### `sigaba.learning.policy.v1` (`meta/learning.json`)

```json
{
  "schema": "sigaba.learning.policy.v1",
  "policy_id": "policy-0001",
  "epoch": {"id": "epoch-0001", "dag_snapshot": "<40hex>", "environment_id": "env-3",
            "core_revision": "<40hex>", "strength_digest": "sha256:..."},
  "families": [{"family_id": "avoid-word", "role": "design",
                "lean_module": "SigabaNeoStd.Benchmarks.Families.AvoidWord",
                "lean_family": "SigabaNeo.Benchmark.Families.AvoidWord.family",
                "revision": "sha256:...", "group": "bootstrap-avoid",
                "seed_bits": 16, "entropy_bits": 16, "max_levels": 8,
                "max_descriptor_bits": 4096, "assessment": "training",
                "bootstrap": true, "approved_by": "SoraSuegami"}],
  "bootstrap_generators": [{"family_id": "...", "generator_id": "...", "version": 1}],
  "notebooks": {"max_tokens": 4096, "max_bytes": 32768,
                "tokenizer": {"kind": "proxy-bytes-div-3", "version": "1"}},
  "curriculum": {"target": 0.40, "lo": 0.20, "hi": 0.60, "min_samples": 20,
                 "exploration_fraction": 0.10, "stale_after_days": 30},
  "promotion": {"screen_pairs": 20, "confirm_pairs": 100, "alpha": 0.05, "delta_ni": 0.05,
                "infra_retries": 1, "provisional_within_family": false,
                "require_family_disjoint": true},
  "profiles": [{"profile_id": "profile-0001", "role": "design", "provider": "mock",
                "model": "mock-1", "settings": {}, "budget": {"max_model_calls": 50,
                "max_input_tokens": 400000, "max_output_tokens": 100000,
                "wall_seconds": 3600, "lean_seconds": 1800}}],
  "cycle": {"tasks": 10, "max_candidates": 30, "alpha": "0.05", "delta_ni": "0.05",
            "app_login": "sigaba-park-gate[bot]"},
  "evaluator": {"enabled": false, "provider": null, "max_trials_per_run": 0}
}
```

`cycle` (optional; these are the defaults): the selection cycle's fixed budget and statistics:
`tasks` shared tasks per cycle and role (1..1000), `max_candidates` notebook pull requests per
cycle over both roles (1..100), the family-wise `alpha` (in (0, 1/2)) and `delta_ni` of its
comparisons, and `app_login`, the gate App's bot login (`<name>[bot]`), the only author of
designation pull requests.

`evaluator.enabled = false` (the default) means the selection cycle runs nothing
(`awaiting_evaluator`).
Probabilities in policy are written as decimal strings or numbers; code converts them to
`fractions.Fraction` through `str` before use.

## Records

### `sigaba.learning.certification.v1`
`role`, `family_id`, `family_revision`, `generator_id`, `version`, `path`, `pr`, `head`
(40-hex), `author`, `files` (`{path: "sha256:.."}`), `seed_bits` k, `levels` L, `entropy_bits`
(certified lower bound h, equal to the policy's requirement when it passed), `required_bits`,
`equivalence` (the family's Lean `SameProblem` name), `certificate_decl`, `generate_decl`,
`lean_result` (verdict, problems), `smoke` (`[{level, seed_commitment, descriptor_sha256,
status}]`), `status` (`certified | rejected | quarantined | superseded`), `reason`,
`source_refs`, `bootstrap` (bool).

### `sigaba.learning.contract.v1`
`contract_id` (= `record_id`), `stage` (`calibration | screen | confirm | anchor | transfer |
cycle`),
`role`, `scope` (`fresh_seed | family_disjoint | future_family`), `provisional` (bool),
`arms`: `[{"arm": "incumbent|candidate|reference|anchor_baseline", "notebook_sha256",
"notebook_bytes", "notebook_tokens" (int or null), "pr": int|null, "head": 40hex|null}]`,
`mixture`: `[{"family_id", "generator_id", "version", "level", "weight": [num, den]}]`,
`excluded_families`, `trials_planned` (int), `profile` (the full profile object), `policy_id`,
`policy_sha256`, `epoch_id`, `calibration_snapshot` (list of calibration record ids),
`rng` (`{"source": "os.urandom", "algorithm": "sigaba-learning-sample-v1"}`),
`seed_commitment_scheme` (`sha256(domain || salt || seed)`), `verifier`
(`{"core_revision", "environment_id"}`), `score_rule` ("binary-v1"), `statistics`
(`{"method": "cp-union-v1", "alpha", "delta_ni"}`; for a cycle the policy's `cycle` values).
A `cycle` contract lists the incumbent first and then every candidate (`arm: "candidate"`, with
its `pr` and `head`; at most 101 arms; other stages have at most two), its `trials_planned` is
`tasks x (1 + candidates)`, and it carries `cycle`: `{"cycle_id": "cycle-<32 hex>", "tasks",
"candidates", "bonferroni_m", "curriculum": "calibrated" | "exploration"}`.
`solvers` (optional: present when the profile names solvers): the task -> solver assignment,
fixed before any model runs; task i (the pair or cycle task index, or the calibration trial's
index) goes to `solvers[i mod len]`, for every arm.

### `sigaba.learning.trial.v1`
`run_id`, `contract_id`, `stage`, `pair_id` (int index within the contract, or null for
calibration; for a cycle the task index, shared by the incumbent's and every candidate's trial of
that task, which are told apart by `notebook_sha256`), `arm`, `role`, `family_id`, `generator_id`, `version`, `level`,
`seed_commitment` (`sha256:..`), `descriptor_sha256`, `notebook_sha256`, `model_reported`,
`started_at`, `ended_at`, `outcome` (`solved | unsolved | infra_error`), `reason`
(`verified | invalid_proof | wrong_target | budget_exhausted | solver_timeout | no_answer |
provider_error | generation_error | verification_infra_error | canceled`), `check`
(`{"verdict", "theorem_sha256"}` or null), `usage` (`{"model_calls", "input_tokens",
"output_tokens", "reasoning_tokens", "cached_tokens", "wall_seconds", "lean_seconds"}`, each int or
null when unavailable), `retries` (int), `certified_value` (`{"kind": "N"|"c", "value": int}` or
null), `solver` (optional: the contract's solver for this task, or null).

### `sigaba.learning.calibration.v1`
`role`, `family_id`, `generator_id`, `version`, `level`, `profile_id`, `reference_notebook_sha256`,
`contract_id`, `trial_ids`, `n`, `successes`, `failures` (`{reason: count}`), `infra_errors`,
`p_hat` (null when n = 0), `ci` (`{"method": "wilson-95", "low", "high"}` or null), `usage`,
`state` (`fresh | stale`), `selected` (bool: the level chosen for this generator),
`eligibility` (`eligible | low_priority | uncalibrated`).

### `sigaba.learning.comparison.v1`
`role`, `contract_id`, `stage`, `scope`, `provisional`, `incumbent_sha256`, `candidate_sha256`,
`pr`, `head`, `pair_refs` (list of `[incumbent_trial_id, candidate_trial_id]`), `n`,
`incumbent_successes`, `candidate_successes`, `w`, `l`, `both_solved`, `both_failed`,
`delta_hat` (float or null), `lower_bound` (float or null), `method` ("cp-union-v1"), `alpha`,
`delta_ni`, `family_size` (optional, stage `cycle`: the number `m` of candidates of the role in
the cycle; `lower_bound` is then at `alpha / m`, Bonferroni), `notebook` (`{"incumbent_bytes", "incumbent_tokens", "candidate_bytes",
"candidate_tokens", "cap_tokens", "tokenizer"}`), `usage` (`{"incumbent": {...},
"candidate": {...}}`), `verdict` (`pass_performance | pass_compression | fail | inconclusive |
awaiting_evaluator | stale | infra_error`), `reason`, `policy_id`, `epoch_id`, `anchor_epoch`
(string or null; set for stage `anchor`), `by_solver` (optional: `{solver: {"n", "w", "l",
"incumbent_successes", "candidate_successes"}}` over the same pairs, summing to the pooled
counts; a breakdown only, the pooled counts decide).

### `sigaba.learning.activation.v1`
`role`, `predecessor_sha256`, `successor_sha256`, `pr`, `head`, `merge_commit`,
`comparison_ids` (a passing `confirm` comparison for the exact head, or a passing `cycle`
comparison for the exact bytes: the designation pull request has its own head), `scope`, `provisional`, `reason` (`improvement | compression | rollback |
bootstrap`), `actor`, `policy_id`, `epoch_id`, `anchor_refs`, `sequence` (int, 1-based per role;
activations are applied in this order and each must name the current active hash as
predecessor: compare-and-swap).

### `sigaba.learning.reveal.v1`
`contract_id`, `items`: `[{"pair_id", "family_id", "generator_id", "version", "level",
"seed_bits": "<0/1 string>", "salt": "<hex>", "seed_commitment", "descriptor_bits"}]`, published
only after the contract's comparison (or calibration) is complete.

### `sigaba.learning.cycle.v1`
`cycle_id`, `role`, `status` (`selection | calibration_only | infra_error`), `contract_id`,
`incumbent_sha256`, `candidates` (`[{"pr", "head", "sha256", "comparison_id", "verdict",
"lower_bound"}]`, first come first served), `winner` (`{"pr", "head", "sha256",
"comparison_id"}` or null), `curriculum` (`{"kind", "mixture"}`: the mixture the next cycle of
the role will use), `curriculum_changed` (against the pointer on `main`), `calibration_ids` (the
calibration records made from the incumbent's trials), `pointer` (the exact
`sigaba.learning.active.v1` object the designation pull request must contain, or null when
nothing changed), `pointer_sha256` (its canonical digest, or null), `reason`, `policy_id`,
`epoch_id`.

### `sigaba.learning.active.v1` (`active/<role>.json` on `main`, not a stored record)
`schema`, `role`, `notebook_sha256` (equal to the sha256 of `notebooks/<role>.md` on `main`),
`curriculum` (`{"kind": "calibrated" | "exploration", "mixture": [{"family_id", "generator_id",
"version", "level", "weight": [num, den]}]}`), `contract_ids` (the cycle contract),
`comparison_ids` (the winner's cycle comparison; carried over while the notebook is unchanged),
`epoch_id`, `policy_id`, `updated_at`. The file is the pointer's JSON (indented, sorted keys);
`learning-decide` compares its canonical form with the cycle record's `pointer`.

## The selection cycle

Every 5 hours (`schedule`), or when a maintainer dispatches the `learning` workflow with action
`cycle`:

1. `cycle-candidates` (read-only token) lists the open, ready (non-draft) pull requests to `main`
   that change only `notebooks/`, orders them by the time they last became ready for review
   (else their creation; ties by number), re-fetches and re-routes each from its head as data
   (author admission included), skips those whose route fails, defers those of a role with an
   open designation pull request and duplicates of earlier bytes, and keeps at most
   `cycle.max_candidates` over both roles. The rest stay queued.
2. `cycle` (the trusted evaluator, `learning-evaluator` Environment) checks that `main`'s
   notebook is the replayed active one, then per role freezes one `cycle` contract and draws
   `cycle.tasks` fresh tasks once (OS CSPRNG, committed, revealed after). The incumbent and every
   candidate get one trial on each of the same tasks (per task in an order derived from its seed
   commitment): at most `tasks x (1 + candidates)` trials per role, whatever the number of open
   pull requests. A role without candidates gets the incumbent's `tasks` trials only
   (calibration-only). With the evaluator disabled, unauthorized or without a profile for the
   role, nothing is run or recorded (`awaiting_evaluator`).
3. Per candidate a `cycle` comparison: `n = tasks` paired outcomes, `cp-union-v1` at `alpha / m`;
   `pass_performance` when `LB > 0`, `pass_compression` when strictly shorter and
   `LB >= -delta_ni` (within the cap), else `fail` / `inconclusive`; the evidence is `fresh_seed`
   and provisional, so it passes only when `promotion.provisional_within_family` is true. An
   infrastructure error is retried on the same task (`promotion.infra_retries`); a candidate with
   an unresolved one stops and cannot win; one of the incumbent stops the role's cycle (no
   winner); a task is never resampled. The winner is the passing candidate with the largest LB
   (ties: fewer tokens, then fewer bytes, then first come).
4. The incumbent's trials become calibration records (one per arm per cycle, reference = the
   incumbent; the curriculum sums all compatible ones: same role, profile and reference
   notebook). The mixture of a cycle is family-balanced over the eligible arms of the role's
   training families, with `curriculum.exploration_fraction` of the weight spread uniformly over
   the arms that still need samples; while no arm is eligible it is the `exploration` mixture,
   uniform over every level of every usable generator version.
5. When there is a winner or the next curriculum differs from `active/<role>.json` on `main`, the
   cycle record names the new pointer and its digest, and `designate` (the gate's App, `gate`
   Environment, `main` only) opens the designation pull request
   `learning/designation/<role>/<12 hex of the cycle id>` changing exactly `active/<role>.json`
   and, with a winner, `notebooks/<role>.md` (the winner's bytes), enables auto-merge (squash,
   merge queue), then comments the result on every evaluated candidate and closes it (the
   winner's comment links the designation pull request; a candidate pushed since keeps its pull
   request open and queued).
6. `learning-decide` passes the designation only if its pointer equals (canonical JSON) a cycle
   record's `pointer`, that cycle's incumbent is the current active notebook, the policy (id and
   digest) and epoch are unchanged, and the notebook bytes, if any, are the cycle's winner with a
   valid passing `cycle` comparison (recomputed from its trials). After the merge, `post-merge`
   activates the notebook from that comparison (compare-and-swap) and the report checks every
   `active/<role>.json` against `notebooks/<role>.md`.

## Deviations from the specification

Decided by the maintainer:

- **Automatic merge of a passing result.** A winning notebook reaches `main` through a
  designation pull request that the gate's App opens and the merge queue merges automatically
  when `learning-decide` passes; certified generators of writers or `automerge` authors are queued
  the same way. The specification (sections 3.2 and 8.6) said a passing verdict is not
  permission to merge.
- **Breadth over depth.** Instead of a screen and a confirmation per notebook pull request (about
  280 model calls each), a fixed budget per cycle: `cycle.tasks` (10) shared tasks per candidate,
  with a Bonferroni correction over the candidates of the cycle. Only large improvements are
  detectable (with no losses, about 7 wins of 10 for a single candidate at alpha = 0.05), and
  the evidence is within-family (`fresh_seed`, provisional): there is no family-disjoint
  confirmation.
- **Calibration from the incumbent's cycle trials**, and an exploration mixture (uniform over all
  certified levels) until arms are calibrated, instead of separate calibration runs (which remain
  available as the manual `calibrate` action).
- **Unattended runs.** For the 5-hourly cycle to run without a person, the required reviewers of
  the `learning-evaluator` Environment must be removed (a maintainer setting); the Environment
  still holds the provider configuration and is limited to `main`.
- **Hosted evaluator.** The evaluator runs on a GitHub-hosted runner. Lean runs in a long-lived
  container of the environment image (`ci/learning/leanworker.py`) with `certify`'s hardening and
  no secret; the evaluator talks to it only through a file queue. Lean (uid 1000) cannot write the
  queue: the runner's user owns `/io` and `/io/requests` (mode 0755; the worker refuses to start
  if Lean's uid owns them or could write them), `/io/responses` becomes root's at start (root
  without CAP_DAC_OVERRIDE writes responses, mode 0644, only after every Lean process of the
  request was killed), and the worker validates every request strictly (sizes capped, a solution
  at most 1 MiB). A timeout, a dead worker or a malformed response is an infrastructure error
  (retried on the same frozen task, never resampled), never a score. The subscriptions'
  credentials (`CLAUDE_CODE_OAUTH_TOKEN`; `CODEX_AUTH_JSON`, written to a private file and copied
  into each codex trial's fresh HOME with mode 0600) are given to the cycle step only, each
  solver receives only its own, and no Lean process receives any (`lean_iface.lean_env` drops
  credential-like variables even on a self-hosted runner).
- **Two models, one notebook per role.** A profile may name several solvers
  (`settings.solvers`); task i of a contract goes to `solvers[i mod len]` for every arm (frozen in
  the contract's `solvers`, recorded per trial as `solver`), and the decision uses the pooled
  paired counts; `by_solver` in a comparison is a breakdown only. An expired login or a used-up
  subscription is a provider error (infrastructure), never `unsolved`.
