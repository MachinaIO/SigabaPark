import Definitions.Def_Foundations_CMACSeededCBC

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
open Foundations.CMACSeededCBC

theorem solution {n L : ℕ} {X : Type} [Fintype X] [DecidableEq X] (z : CBCInput n L) (e : Block n → X ↪ CBCInput n L) (disjoint : ∀ s x,e s x≠z)
    (a : Tree X (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q)
    (pf : ∀ g : CBCInput n L → Block n,CBCPrefixFree (z::(transcript (g ∘ e (g z)) a).2.map (e (g z)))) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (X → Block n)
    let tags := U.map (fun f => cbcMacFinite f ∘ e (cbcMacFinite f z))
    |prob (tags.map (fun f => (transcript f a).1)) (·=true)-
      prob (R.map (fun f => (transcript f a).1)) (·=true)| ≤ ((Q+1:ℕ):ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  exact Foundations.CMACSeededCBC.smooth z e disjoint a Q limit pf
