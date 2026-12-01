import Definitions.Def_Foundations_FDHNativeCost

open Foundations SigabaNeo Cslib ROM FDHNativeCost

/-- Fixed-key ROM FDH preimage simulation on native tapes. For adaptive hash and signing queries, the TDP forward evaluator and shared root host reproduce the real transcript, including both histories, with zero statistical loss. -/
theorem solution (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk : Word)
    (allow : Word → Bool) (f inv : Word → Word)
    (law : ∀ x,x.length≤h.outLen → f x∈(TDF.eval p i pk x).support)
    (pres : Winternitz.LenPres h.outLen f) (inverse : Function.LeftInverse inv f)
    (A : Machine 2) (input : Word) :
    (((FDHNativeRelay.machine h (TDF.paramsWord p) pk (i.machine TDF.Alg.eval) A).runWith
      (FDHNativeRelay.rootHost h allow) input empty).map (Prod.map id (FDHROM.visible f))) =
      A.runWith (FDHROM.real h allow inv) input empty := by
  exact FDHNativeCost.tdf h p i pk allow f inv law pres inverse A input
