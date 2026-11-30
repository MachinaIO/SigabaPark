import Definitions.Def_Foundations_IDClosedRewind

/-! # The one-attempt verifier used by a three-channel direct attacker
Only the verifier's two operational laws are required, including its behavior
on malformed commitments and responses. The commitment can be bounded or
normalized by the specified storage function before the challenge is delivered. -/
namespace Foundations.IDDirectBridge
open SigabaNeo Cslib Turing MultiTapeMachine SchnorrID RewindKit CoinLog StopSim
open scoped ENNReal
abbrev W := List Bool
structure Laws (p : ID.Params) (I : Impl ID.sig) (ℓ : ℕ) (vk : W) (keep : W → W) (good : W → W → W → Prop) : Prop where
  verify1 : ∀ u,ID.verify1 p I vk u=(uniformWord ℓ).map (fun c => (c,vstOf (keep u) c))
  verify2 : ∀ u c z,c.length=ℓ → ∀ b∈(ID.verify2 p I vk (vstOf (keep u) c) z).support,
    (b=encBit true ↔ good u c z)
variable {p : ID.Params} {impl : Impl ID.sig} {ℓ : ℕ} {vk : W} (keep : W → W) (good : W → W → W → Prop)
def update {ℓ : ℕ} (q : Q3) (sr : RState) (c : Chal ℓ) : RState :=
  (⟨sr.1.impersonating, sr.1.provers,
      sr.1.verifiers ++ [some (vstOf (keep q.2) (List.ofFn c), true)],
      sr.1.attempts + 1, sr.1.won⟩, sr.2)

theorem stop (hl : Laws p impl ℓ vk keep good) (sk : List Bool) (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = true) :
    orec p impl vk sk q sr =
      (Probability.PMF.uniformOfFintype (Chal ℓ)).map fun c => (ansF q sr c, (update keep) q sr c) := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3⟩ := h
  simp only [stopQ, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨rfl, himp⟩ := hs
  have hm : ID.mayOpenVerifier ID.Attack.direct s = true := by
    simp only at h1 h3
    simp [ID.mayOpenVerifier, himp, ID.Attack.direct, h3, ID.GameState.attemptPending, h1]
  rw [orec, odir_one, hm, if_pos rfl, hl.verify1, uniformWord_eq, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  refine congrArg (fun f => PMF.map f (Probability.PMF.uniformOfFintype (Chal ℓ)))
    (funext fun c => ?_)
  simp only [Function.comp_apply, ansF, update, himp, if_true]
  have h12 : ¬ ((1 : Fin 3) = 2) := by decide
  simp [h12]

/-! ### After the stopping point -/

def after {ℓ : ℕ} (u : List Bool) (c : Chal ℓ) (pend : Bool) (wz : Option (List Bool)) : RState :=
  (⟨true, [], [if pend then some (vstOf (keep u) (List.ofFn c), true) else none], 1,
    wz.isSome⟩, wz)

theorem update_pre {ℓ : ℕ} (q : Q3) (c : Chal ℓ) :
    update keep q (preSt true).1 c = after keep q.2 c true none := rfl

open Classical in
/-- **The post-attempt answers**, explicitly. -/
noncomputable def answer {ℓ : ℕ} (u : List Bool) (c : Chal ℓ) (pend : Bool)
    (wz : Option (List Bool)) (q : Q3) : List Bool × RState :=
  if q.1 = 2 ∧ pend = true then
    match finZ q.2 with
    | some z =>
      (encBit (decide (good u (List.ofFn c) z)),
        after keep u c false
          (if wz = none ∧ good u (List.ofFn c) z then some z else wz))
    | none => ([], after keep u c pend wz)
  else ([], after keep u c pend wz)

theorem post (hl : Laws p impl ℓ vk keep good) (sk : W) (u : List Bool) (c : Chal ℓ) (pend : Bool) (wz : Option (List Bool))
    (hw : pend = true → wz = none) (q : Q3) :
    orec p impl vk sk q (after keep u c pend wz) =
      PMF.pure (answer keep good u c pend wz q) := by
  obtain ⟨i, w⟩ := q
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [orec, odir_zero, PMF.pure_map, answer]
    simp [after]
  · have hm : ID.mayOpenVerifier ID.Attack.direct (after keep u c pend wz).1 = false := by
      simp [ID.mayOpenVerifier, after, ID.Attack.direct]
    simp only [orec, odir_one, hm, Bool.false_eq_true, ite_false, PMF.pure_map, answer]
    simp
  · rw [orec, odir_two]
    simp only [answer, true_and, finZ]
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
    · have hg : (after keep u c pend wz).1.verifiers.getD j none = none := by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp [after]
      simp only [hg, Option.some.injEq, hj0, ite_false]
      simp [PMF.pure_map]
    subst hj0
    cases pend with
    | false => cases wz <;> simp [after, PMF.pure_map]
    | true =>
      have hwz := hw rfl
      subst hwz
      simp only [after, ite_true, List.getD_cons_zero]
      rw [PMF.map_comp]
      refine map_eq_pure_of_const _ _ _ fun b hb => ?_
      have hc : (List.ofFn c).length = ℓ := List.length_ofFn
      have hb' := hl.verify2 u (List.ofFn c) z hc b hb
      simp only [Function.comp_apply, zOf_of_decode hd]
      by_cases hacc : good u (List.ofFn c) z
      · have hbe : b = encBit true := hb'.2 hacc
        simp [hbe, hacc]
      · have hbe : (b == encBit true) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => hacc (hb'.1 h)
        simp [hbe, hacc]

end Foundations.IDDirectBridge
