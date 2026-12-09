import Definitions.Def_Foundations_BonehFranklinIndexedSimulator

/-! # Guessing a first lookup in the full Boneh–Franklin ROM trace
The lazy cache grows at its head. Its reversed keys therefore record the
first-lookup order, including private scheme lookups. A uniform guess fixed
before the adaptive run selects the challenge coordinate with exactly the
reciprocal index-space probability on every eligible terminal transcript.
-/
namespace Foundations.BonehFranklin.Guessing
open SigabaNeo Cslib ROM
open scoped ENNReal
abbrev Trace := Word × IBE.GameState × ROM.State
def history (t : Trace) := (t.2.2.table.map Prod.fst).reverse
def selected (b : Bool) (t : Trace) := t.2.1.targets[if b then 1 else 0]?
def locate (Q : ℕ) (b : Bool) (t : Trace) : Option (Fin (Q+1)) := do
  let id ← selected b t
  let n := (history t).idxOf id
  if h : id∈history t ∧ n<Q+1 then some ⟨n,h.2⟩ else none

theorem eligible (Q : ℕ) (b : Bool) (t : Trace) (i : Word) (h : selected b t=some i)
    (mem : i∈history t) (cap : (history t).length≤Q+1) :
    ∃ j, locate Q b t=some j ∧ j.val=(history t).idxOf i := by
  have ht := (List.idxOf_lt_length_iff.mpr mem).trans_le cap
  simp [locate,h,mem,show (history t).idxOf i ≤ Q by omega]

noncomputable def game (Q : ℕ) (b : Bool) (D : PMF Trace) : PMF (Option Trace) :=
  (Probability.PMF.uniformOfFintype (Fin (Q+1))).bind fun j =>
    D.map fun t => if locate Q b t=some j then some t else none

theorem point_mass (Q : ℕ) (b : Bool) (D : PMF Trace) (t : Trace) :
    game Q b D (some t) =
      if (locate Q b t).isSome then D t * ((Q+1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  let U := Probability.PMF.uniformOfFintype (Fin (Q+1))
  change (U.bind (fun j => D.bind fun s => PMF.pure (if locate Q b s=some j then some s else none))) (some t)=_
  rw [PMF.bind_comm U D,PMF.bind_apply]
  have term (s : Trace) :
      (U.bind fun j => PMF.pure (if locate Q b s=some j then some s else none)) (some t) =
      if s=t then (if (locate Q b t).isSome then ((Q+1 : ℕ) : ℝ≥0∞)⁻¹ else 0) else 0 := by
    have one (j : Fin (Q+1)) :
        PMF.pure (if locate Q b s=some j then some s else none) (some t) =
          (if s=t ∧ locate Q b t=some j then (1 : ℝ≥0∞) else 0) := by
      by_cases h : s=t <;> by_cases k : locate Q b s=some j <;> simp_all [PMF.pure_apply,eq_comm]
    rw [PMF.bind_apply]
    simp only [one,U,Probability.PMF.uniformOfFintype_apply,Fintype.card_fin]
    by_cases hs : s=t
    · subst s; cases e : locate Q b t <;> simp [mul_ite]
    · simp [hs]
  simp_rw [term]
  simp [mul_ite]

theorem privacy_mass (P : Pairing.Certified.Params) (p : IBE.Params) (C : Components)
    (b : Bool) (A : Machine 3) (Q : ℕ) (t : Trace) (i : Word) (h : selected b t=some i)
    (mem : i∈history t) (cap : (history t).length≤Q+1) :
    game Q b (privacyExp P.val p C b A) (some t)=
      privacyExp P.val p C b A t * ((Q+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨j,hj,_⟩ := eligible Q b t i h mem cap
  rw [point_mass,hj];rfl

end Foundations.BonehFranklin.Guessing
