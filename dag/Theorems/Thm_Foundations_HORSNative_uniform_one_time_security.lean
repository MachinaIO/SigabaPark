import Definitions.Def_Foundations_HORSNative

open Foundations Foundations.HORSNative SigabaNeo Cslib Foundations.GeneralLamport.Native

theorem Foundations.HORSNative.uniform_one_time_security : ∃ C d : ℕ, ∀ (p : Params) (A : Machine 1), ∃ j : Fin p.ids.length,
    let a := config p
    let D := Clocked.distinguisher a A
    let B := Clocked.inverter a A j
    D.cost≤C*(a.resources.size+1)^d*A.cost ∧ B.cost≤C*(a.resources.size+1)^d*A.cost ∧
    prob (Signature.forgeExp p.q a.impl (some 1) A) (Signature.Wins p.q) ≤
      p.ids.length*((IterOneWay.iowExp (Lamport.owParams p.level p.p.outLen) p.g B) true).toReal+
      |outputsOne (PRF.prfExp p.p (PRF.realFun p.p p.I) D)-outputsOne (PRF.prfExp p.p (PRF.idealFun p.p) D)| := by
  sorry
