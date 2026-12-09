import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec
import Definitions.Def_Foundations_RewindKit

/-!
# Schnorr identification: the rewinding attacker as a two-pass (log and replay) experiment

Boneh–Shoup (v0.6), proof of Theorem 19.1 (pp. 757–760), under the satisfiable laws `LawsC`
(`Def_Foundations_Impl_SchnorrIDC`). The forked experiment `forkOutC` runs **two continuations**
of the impersonator `A` at the impersonation attempt; a machine cannot copy a continuation. This
file shows that `forkOutC` **is** the law of an experiment a machine performs directly
(`twoPassOutC`):

1. **pass 1**: run `A` on `vk = g^α` against the recording challenger (`RewindKit.recO` of
   `orec`, which also stores the answer `(j, c)` to the attempt), logging `A`'s coins until the
   attempt (`RewindKit.runLog`); run to the end;
2. **pass 2**: run `A` again from the start, against a fresh copy of the challenger, with the
   logged coins first and fresh coins after (`RewindKit.runFrom`);
3. `finC`: if both runs are won and the two recorded challenges differ, output `extWord` of the
   challenges and the recorded responses (`Δz / Δc`), else nothing.

**Result** `forkOutC_eq_twoPassOutC`: under `LawsC`, `forkOutC P p ℓ impl A α = twoPassOutC P p impl A α`
(an equality of laws). The challenger is deterministic before the attempt (`orec_det`: no verifier
instance exists, `Inv0`), so the replayed pass reaches the attempt with the same configuration
(`RewindKit.runFrom_eq_resume`), and at the attempt it draws a uniform challenge (`orec_stopC`).

Consequently the machine part of Theorem 19.1 reduces to building a machine for the two-pass
experiment: `TwoPassReductionC` (same cost form as `RewindReductionC`) implies `RewindReductionC`
(`rewindReductionC_of_twoPass`); the open node is `Foundations.SchnorrID.twoPass_machineC`.

**Machine plan for `twoPass_machineC`** (not done here). `B` on input `g^α` (`w` bits): simulate
`A` (its tapes, plus one log tape) with each step's coin also written on the log tape (one cell,
constant overhead per step) until the attempt, which `B` recognizes in its finite control (the
first channel-1 query after a channel-0 query: `stopQ`); answer `A`'s queries itself (before the
attempt they are `[]`; at the attempt `(j, c)` with `c` from `ℓ` coins, stored with the cut
commitment `cutW u` on a store tape; a verifier finish `(j, z)` is checked with the `Acc`
arithmetic of `Def_Foundations_Schnorr_Machines`, cut at the length of a scalar as in
`Def_Foundations_SchnorrIDC_SimOracle`, which gives a domination instead of an equality); then
erase `A`'s tapes (at most `time A` cells each), rewind the log, rerun `A` reading coins from the
log until its blank end, then fresh coins; finally run the extractor. All overheads are constant
per simulated step or polynomial in `w + ℓ` per query, so the cost form `K · cost A · (w+ℓ+1)^e`
is expected to be reachable (the log is on a work tape, not in a handler state read by a routine
of bounded clock, which would charge `time A` per coin and give `cost A²`).
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib RewindKit
open scoped ENNReal

/-- The challenge word recorded in an attempt answer `(j, c)`. -/
noncomputable def chOf (r : List Bool) : List Bool :=
  match decodeArgs 2 r with
  | some [_, c] => c
  | _ => []

theorem decodeArgs_encodeTuple' (xs : List (List Bool)) :
    decodeArgs xs.length (encodeTuple xs) = some xs := by
  have h : ∃ xs' : List (List Bool), xs'.length = xs.length ∧ encodeTuple xs' = encodeTuple xs :=
    ⟨xs, rfl, rfl⟩
  rw [decodeArgs]
  simp only [h, ↓reduceDIte]
  congr 1
  exact encodeTuple_injective (Classical.choose_spec h).2

theorem chOf_ansF {ℓ : ℕ} (q : Q3) (sr : RState) (c : Chal ℓ) :
    chOf (ansF q sr c) = List.ofFn c := by
  rw [chOf, ansF, show (2 : ℕ) = [unary sr.1.verifiers.length, List.ofFn c].length from rfl,
    decodeArgs_encodeTuple']

/-- The end of one pass: `A`'s output, the challenger's state, the recorded attempt answer. -/
abbrev PassEnd := List Bool × (RState × Option (List Bool))

variable (P : ZpParams)

/-- **The final step of the two-pass attacker**: both passes won, with distinct recorded
challenges: the extracted word. -/
noncomputable def finC (x x' : PassEnd) : Option (List Bool) :=
  match x.2.2, x'.2.2 with
  | some r, some r' =>
    if x.2.1.1.won && x'.2.1.1.won && (chOf r != chOf r') then
      some (extWord P (chOf r) (x.2.1.2.getD []) (chOf r') (x'.2.1.2.getD []))
    else none
  | _, _ => none

variable (p : ID.Params) (impl : Impl ID.sig)

/-- **The two-pass experiment** of the rewinding attacker on the instance `g^α`. -/
noncomputable def twoPassOutC (A : Machine 3) (α : ℕ) : PMF (Option (List Bool)) :=
  (twoPass (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (stopR stopQ)
      (progOf p A (vkOf P α)) (({}, none), none)).map fun xx => finC P xx.1 xx.2

/-- **The machine part, two-pass form**: every impersonator `A` has a DL attacker `B` of cost at
most `K · cost A · (w + ℓ + 1)^e` whose output law dominates, at every word, that of the two-pass
experiment on `g^α`, for every `α ∈ Z_q`. -/
def TwoPassReductionC (ℓ : ℕ) (K e : ℕ) : Prop :=
  ∀ A : Machine 3, ∃ B : Machine, B.cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
    ∀ α, α < P.q → ∀ w, twoPassOutC P p impl A α (some w) ≤ B.run (P.elt α) w

variable {P p impl}

/-- Before the attempt the recording challenger answers by a point mass. -/
theorem orec_det (vk sk : List Bool) (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = false) : ∃ r, orec p impl vk sk q sr = PMF.pure r := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3⟩ := h
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨_, by rw [orec, odir_zero, PMF.pure_map]⟩
  · have himp : s.impersonating = false := by simpa [stopQ] using hs
    have hm : ID.mayOpenVerifier ID.Attack.direct s = false := by
      simp [ID.mayOpenVerifier, himp, ID.Attack.direct]
    exact ⟨_, by rw [orec, odir_one, hm, ite_eq_right (by simp), PMF.pure_map]⟩
  · simp only at h1
    have hg : ∀ j, s.verifiers.getD j none = none := fun j => by rw [h1]; rfl
    rw [orec, odir_two]
    split
    · split
      · rw [hg]; exact ⟨_, PMF.pure_map _ _⟩
      · exact ⟨_, PMF.pure_map _ _⟩
    · exact ⟨_, PMF.pure_map _ _⟩

/-- The pre-attempt invariant of the recording challenger. -/
def InvR (st : RState × Option (List Bool)) : Prop := Inv0 st.1 ∧ st.2 = none

theorem recO_invR (vk sk : List Bool) (q : Q3) (st : RState × Option (List Bool)) (h : InvR st)
    (hs : stopR stopQ q st = false) :
    ∀ x ∈ (recO (orec p impl vk sk) stopQ q st).support, InvR x.2 := by
  obtain ⟨h0, hn⟩ := h
  have hs' : stopQ q st.1 = false := by simpa [stopR, hn] using hs
  intro x hx
  rw [recO, PMF.support_map] at hx
  obtain ⟨rs, hrs, rfl⟩ := hx
  refine ⟨orec_inv0 p impl vk sk q st.1 h0 hs' rs hrs, ?_⟩
  simp [hs', hn]

theorem recO_det (vk sk : List Bool) (q : Q3) (st : RState × Option (List Bool)) (h : InvR st)
    (hs : stopR stopQ q st = false) : ∃ r, recO (orec p impl vk sk) stopQ q st = PMF.pure r := by
  obtain ⟨h0, hn⟩ := h
  have hs' : stopQ q st.1 = false := by simpa [stopR, hn] using hs
  obtain ⟨r, hr⟩ := orec_det (p := p) (impl := impl) vk sk q st.1 h0 hs'
  exact ⟨_, by rw [recO, hr, PMF.pure_map]⟩

/-- **The forked experiment is the two-pass experiment** (under `LawsC`). -/
theorem forkOutC_eq_twoPassOutC {ℓ t : ℕ} (hl : LawsC P p ℓ t impl) (A : Machine 3) (α : ℕ) :
    forkOutC P p ℓ impl A α = twoPassOutC P p impl A α := by
  rw [twoPassOutC, twoPass_eq (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (stopR stopQ) InvR (recO_invR _ _) (recO_det _ _)
    _ _ ⟨⟨rfl, rfl, rfl⟩, rfl⟩, splitRun_recO, PMF.bind_map, PMF.map_bind, forkOutC]
  refine bind_congr_support _ fun o ho => ?_
  rcases o with ⟨a, s⟩ | ⟨q, s, k⟩
  · simp only [Function.comp_apply, liftO]
    simp only [Split.resume, PMF.pure_bind, PMF.pure_map, ansAtC, Split.answer, forkResult, Split.okW,
      Bool.false_and, Bool.false_eq_true, ite_false]
    simp [finC]
  · obtain ⟨h0, hst⟩ := inv_of_inr p impl _ _ _ q s k ho
    simp only [Function.comp_apply, liftO]
    rw [resume_recO_inr (orec p impl (vkOf P α) (sc P α)) stopQ q s k hst, orec_stopC hl α (sc P α) q s h0 hst, PMF.bind_map]
    simp only [Function.comp_apply, PMF.bind_bind, PMF.map_bind]
    congr 1; funext c
    rw [PMF.bind_comm]
    simp only [ansAtC, Split.answer, PMF.bind_map, PMF.map_comp]
    congr 1; funext x
    congr 1; funext c'
    congr 1; funext x'
    simp only [Function.comp_apply, finC, chOf_ansF, forkResult, Split.okW, winW]
    congr 3
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
    exact not_congr ⟨fun h => h ▸ rfl, fun h => List.ofFn_injective h⟩

/-- **The two-pass machine part gives the rewinding machine part.** -/
theorem rewindReductionC_of_twoPass {ℓ t K e : ℕ} (hl : LawsC P p ℓ t impl)
    (h : TwoPassReductionC P p impl ℓ K e) : RewindReductionC P p ℓ impl K e := by
  intro A
  obtain ⟨B, hc, hB⟩ := h A
  exact ⟨B, hc, fun α hα w => by rw [forkOutC_eq_twoPassOutC hl]; exact hB α hα w⟩

end SchnorrID
end Foundations
