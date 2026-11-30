import Definitions.Def_Foundations_SchnorrID_SimSpec

/-!
# Schnorr identification: the challenger's answers in the closed simulation, explicitly

Support for `Foundations.SchnorrID.simSpec_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1,
pp. 757–760, under `LawsC`). The step conditions `SimSpec` of `Def_Foundations_SchnorrID_SimSpec`
are stated against the recording challenger (`recO (orec …) stopQ` before the attempt, `orec …`
after it). This file computes its answers on the reachable states as **point masses of explicit
functions**, which is all a closed simulator has to reproduce:

* **before the attempt** the state is `preSt imp` (only the flag "impersonation begun"):
  `stopR_preSt` (the attempt is a channel-`1` query with the flag set) and `recO_preSt` (every other
  query is answered `[]`; a channel-`0` query sets the flag);
* **at the attempt** with challenge `c` the state becomes `postSt P u c true none` (`updFC_preSt`),
  `u` the attempt query (the commitment);
* **after the attempt** the state is `postSt P u c pend wz` (`pend`: the attempt verifier is still
  open; `wz`: the recorded winning response): `orec_postSt` (under `LawsC`) answers by the point
  mass `postAns`: a channel-`2` query `w` with `finZ w = some z` (`w` decodes to `(unary 0, z)`)
  while `pend` closes the verifier, answers `encBit [Acc]` and records `z` if it accepts; every
  other query is answered `[]` and changes nothing.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib RewindKit
open scoped ENNReal

/-! ### Before the attempt -/

/-- The pre-attempt states: the flag "impersonation begun", nothing recorded. -/
def preSt (imp : Bool) : RState × Option (List Bool) :=
  ((({ impersonating := imp } : ID.GameState), none), none)

theorem stopR_preSt (q : Q3) (imp : Bool) :
    stopR stopQ q (preSt imp) = (decide (q.1 = 1) && imp) := by
  simp [stopR, stopQ, preSt]

theorem preSt_init : preSt false = ((({} : ID.GameState), none), none) := rfl

theorem recO_preSt (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool) (q : Q3) (imp : Bool)
    (h : stopR stopQ q (preSt imp) = false) :
    recO (orec p impl vk sk) stopQ q (preSt imp) =
      PMF.pure ([], preSt (imp || decide (q.1 = 0))) := by
  obtain ⟨i, w⟩ := q
  have hs : stopQ (i, w) (preSt imp).1 = false := by
    simpa [stopR, preSt] using h
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [recO, orec, odir_zero, PMF.pure_map, hs, Bool.false_and, Bool.false_eq_true,
      ite_false]
    simp [preSt]
  · have himp : imp = false := by simpa [stopQ, preSt] using hs
    subst himp
    have hm : ID.mayOpenVerifier ID.Attack.direct (preSt false).1.1 = false := by
      simp [ID.mayOpenVerifier, preSt, ID.Attack.direct]
    simp only [recO, orec, odir_one, hm, Bool.false_eq_true, ite_false, PMF.pure_map, hs,
      Bool.false_and]
    simp [preSt]
  · have hg : ∀ j, (preSt imp).1.1.verifiers.getD j none = none := fun j => rfl
    simp only [recO, orec, hs, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [odir_two]
    split
    · split
      · rw [hg]; simp [preSt]
      · simp [preSt]
    · simp [preSt]

/-! ### After the attempt -/

variable (P : ZpParams)

/-- The post-attempt states: the attempt query `u`, the challenge `c`, whether the attempt
verifier is still open, and the recorded winning response. -/
def postSt {ℓ : ℕ} (u : List Bool) (c : Chal ℓ) (pend : Bool) (wz : Option (List Bool)) : RState :=
  (⟨true, [], [if pend then some (vstOf (cutW P u) (List.ofFn c), true) else none], 1,
    wz.isSome⟩, wz)

theorem updFC_preSt {ℓ : ℕ} (q : Q3) (c : Chal ℓ) :
    updFC P q (preSt true).1 c = postSt P q.2 c true none := rfl

/-- The response of a verifier-finish word addressed to the verifier `0`. -/
noncomputable def finZ (w : List Bool) : Option (List Bool) :=
  match decodeArgs 2 w with
  | some [jw, z] => if ID.decodeIndex jw = some 0 then some z else none
  | _ => none

open Classical in
/-- **The post-attempt answers**, explicitly. -/
noncomputable def postAns {ℓ : ℕ} (α : ℕ) (u : List Bool) (c : Chal ℓ) (pend : Bool)
    (wz : Option (List Bool)) (q : Q3) : List Bool × RState :=
  if q.1 = 2 ∧ pend = true then
    match finZ q.2 with
    | some z =>
      (encBit (decide (Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z)),
        postSt P u c false
          (if wz = none ∧ Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z then some z else wz))
    | none => ([], postSt P u c pend wz)
  else ([], postSt P u c pend wz)

theorem map_eq_pure_of_const {X Y : Type} (μ : PMF X) (F : X → Y) (y : Y)
    (h : ∀ x ∈ μ.support, F x = y) : μ.map F = PMF.pure y := by
  have h1 := StopSim.map_apply_eq_one μ F y h
  ext z
  by_cases hz : z = y
  · subst hz; rw [h1, PMF.pure_apply, if_pos rfl]
  · rw [PMF.pure_apply, if_neg hz]
    by_contra hne
    have hm : z ∈ (μ.map F).support := hne
    rw [(PMF.apply_eq_one_iff _ _).1 h1] at hm
    exact hz hm

variable {P}

theorem decodeIndex_eq_zero {jw : List Bool} {j : ℕ} (h : ID.decodeIndex jw = some j) :
    j = 0 ↔ jw = [] := by
  unfold ID.decodeIndex at h
  split_ifs at h with hj
  · simp only [Option.some.injEq] at h
    subst h
    exact List.length_eq_zero_iff

theorem zOf_of_decode {w jw z : List Bool} (h : decodeArgs 2 w = some [jw, z]) : zOf w = z := by
  simp [zOf, h]

open Classical in
/-- **After the attempt the recording challenger answers by the point mass `postAns`.** -/
theorem orec_postSt {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig} (hl : LawsC P p ℓ t impl)
    (α : ℕ) (u : List Bool) (c : Chal ℓ) (pend : Bool) (wz : Option (List Bool))
    (hw : pend = true → wz = none) (q : Q3) :
    orec p impl (vkOf P α) (sc P α) q (postSt P u c pend wz) =
      PMF.pure (postAns P α u c pend wz q) := by
  obtain ⟨i, w⟩ := q
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [orec, odir_zero, PMF.pure_map, postAns]
    simp [postSt]
  · have hm : ID.mayOpenVerifier ID.Attack.direct (postSt P u c pend wz).1 = false := by
      simp [ID.mayOpenVerifier, postSt, ID.Attack.direct]
    simp only [orec, odir_one, hm, Bool.false_eq_true, ite_false, PMF.pure_map, postAns]
    simp
  · rw [orec, odir_two]
    simp only [postAns, true_and, finZ]
    rcases hd : decodeArgs 2 w with _ | xs
    · simp [PMF.pure_map]
    rcases xs with _ | ⟨jw, _ | ⟨z, _ | ⟨x3, xs⟩⟩⟩
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    swap
    · simp [PMF.pure_map]
    simp only
    rcases hj : ID.decodeIndex jw with _ | j
    · simp [PMF.pure_map]
    by_cases hj0 : j = 0
    swap
    · have hg : (postSt P u c pend wz).1.verifiers.getD j none = none := by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp [postSt]
      simp only [hg, Option.some.injEq, hj0, ite_false]
      simp [PMF.pure_map]
    subst hj0
    cases pend with
    | false => cases wz <;> simp [postSt, PMF.pure_map]
    | true =>
      have hwz := hw rfl
      subst hwz
      simp only [postSt, ite_true, List.getD_cons_zero]
      rw [PMF.map_comp]
      refine map_eq_pure_of_const _ _ _ fun b hb => ?_
      have hc : (List.ofFn c).length = ℓ := List.length_ofFn
      have hb' := hl.verify2 α u (List.ofFn c) z hc b hb
      simp only [Function.comp_apply, zOf_of_decode hd]
      by_cases hacc : Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z
      · have hbe : b = encBit true := hb'.2 hacc
        simp [hbe, hacc]
      · have hbe : (b == encBit true) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => hacc (hb'.1 h)
        simp [hbe, hacc]

end SchnorrID
end Foundations
