import Definitions.Def_Foundations_SafePrimeDistribution
import Definitions.Def_Foundations_HashGameAverage

/-! # Collision and discrete-log experiments for the signed-residue hash -/
namespace Foundations.SafePrimeDigest
open Foundations.DLog Foundations.Schnorr Cslib Cslib.Probability
variable (P : ZpParams) (hv : P.Valid) (odd : P.q%2=1)
abbrev Finder (P : ZpParams) := ZMod P.p → ZMod P.p → PMF (Msg P.q × Msg P.q)
noncomputable def attack (A : Finder P) (target : ZMod P.p) : PMF (ZMod P.q) :=
  letI := fact_q hv
  (A (root P (gen P)) (root P target)).map fun z => solve z.1 z.2

open Classical in
noncomputable def wins (A : Finder P) (γ : Fin P.q) :=
  let x := root P (gen P)
  let y := root P (gen P^γ.val)
  (A x y).toOuterMeasure {z | z.1 ≠ z.2 ∧ digest x y z.1 = digest x y z.2}

include odd in
theorem game_reduction (A : Finder P) (γ : Fin P.q) :
    wins P A γ ≤ attack P hv A (gen P^γ.val) (γ.val : ZMod P.q) := by
  classical
  unfold attack wins
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  apply MeasureTheory.measure_mono
  rintro ⟨a,b⟩ ⟨ne,he⟩
  exact extract hv odd γ.val a b ne he
end Foundations.SafePrimeDigest
