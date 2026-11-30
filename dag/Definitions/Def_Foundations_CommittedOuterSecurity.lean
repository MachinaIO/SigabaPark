import Definitions.Def_Foundations_CommittedOuterMachines

/-! # Adaptive distinguishing bound for the two implemented protocol views -/
namespace Foundations.CommittedOuterSecurity
open Cslib Probability.PMF CommittedCircuit ConversationNativeBound CommittedOuterCoins
variable {q n m t : ℕ} [Fact q.Prime] {G V C S Ω : Type} [Fintype G] [Fintype V] [Fintype Ω]
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable {g : G} {ι : C ↪ ZMod q} (E : CommittedOuterMachines.Ops (n:=n) (m:=m) (V:=V) g ι t)
  (seed : PMF Ω) (start : Ω → First q n m V C S) (D : S → Transcript q n m G V → PMF Bool)

noncomputable def experiment (b : Bool) :=
  seed.bind fun s => let a := start s
                     (if b then CommittedOuterMachines.sim E a.F a.challenge
                      else CommittedOuterMachines.real E a.x a.F a.challenge).bind (D a.state)

theorem security (hg : Function.Bijective (fun a : ZMod q => a • g))
    (P : CommittedCompiledTest.Ports g ι (seed.map start) D t) (δ : ℝ)
    (h : ∀ i,|(game (CommittedCompiledTest.components P) (CommittedNativeReduction.bases (q:=q) g)
      (realPair (q:=q) g) i true).toReal - (game (CommittedCompiledTest.components P)
      (CommittedNativeReduction.bases (q:=q) g) (fun _ => randomPair) i true).toReal| ≤ δ) :
    let e := ((2^t%q:ℕ):ℝ)/(2:ℝ)^t
    |(experiment E seed start D false true).toReal-(experiment E seed start D true true).toReal| ≤
      ((1+m)+k n m:ℕ)*e + m*(δ+2*((2*(m-1)+CommittedTerminal.count n m:ℕ)*e)) +
      ((1+(m+m))+k n m:ℕ)*e := by
  let e := ((2^t%q:ℕ):ℝ)/(2:ℝ)^t
  have R : dist (experiment E seed start D false) (adaptive g ι (seed.map start) D false) ≤ ((1+m)+k n m:ℕ)*e := by
    simp only [experiment,adaptive,PMF.bind_map,Function.comp_apply,Bool.false_eq_true,↓reduceIte]
    apply ConversationHybridError.mix
    intro s
    exact (dist_bind_le ..).trans (CommittedOuterMachines.honest E hg _ _ _)
  have T : dist (experiment E seed start D true) (adaptive g ι (seed.map start) D true) ≤ ((1+(m+m))+k n m:ℕ)*e := by
    simp only [experiment,adaptive,PMF.bind_map,Function.comp_apply,↓reduceIte]
    apply ConversationHybridError.mix
    intro s
    exact (dist_bind_le ..).trans (CommittedOuterMachines.simulated_law E hg _ _)
  have r := (abs_toOuterMeasure_toReal_sub_le_dist _ _ {true}).trans R
  have s := (abs_toOuterMeasure_toReal_sub_le_dist _ _ {true}).trans T
  simp only [PMF.toOuterMeasure_apply_singleton] at r s
  have v := CommittedCompiledTest.security P hg δ h
  dsimp only
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp r).1,(abs_le.mp r).2,(abs_le.mp s).1,(abs_le.mp s).2,
    (abs_le.mp v).1,(abs_le.mp v).2]
end Foundations.CommittedOuterSecurity
