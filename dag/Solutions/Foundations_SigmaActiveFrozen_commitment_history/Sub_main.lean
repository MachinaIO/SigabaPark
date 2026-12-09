import Definitions.Def_Foundations_SigmaActiveFrozen

open Classical
open Foundations
open SigabaNeo Cslib Turing SigmaNativeFinalResume
open Foundations.SigmaActiveFrozen

/-- The original verifier challenge is used at most once. The state records the raw commitment, challenge and first well-formed finishing response. -/
theorem solution {C : Type} (A : Machine 5) (s : Saved A) (enc : C → W) (check : W → C → W → Bool) (c : C) :
    let r := play A s enc check c
    r.1=execute enc check c (A.machine.runFromCoins ask s.bits s.cfg) {} ∧
      r.2.head?=r.1.2.opened.map Prod.fst := by
  exact Foundations.SigmaActiveFrozen.replay A s enc check c
