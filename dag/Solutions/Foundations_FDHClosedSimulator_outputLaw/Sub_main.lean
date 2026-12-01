import Definitions.Def_Foundations_FDHClosedSimulator

open Foundations SigabaNeo Cslib ROM FDHClosedSimulator

/-- Oracle-free fixed-key FDH output simulation. A clocked adversary with unrestricted messages through the public length cutoff sees exactly the same output distribution as in the genuine inverse-signing ROM experiment. -/
theorem solution (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk : Word)
    (f inv : Word → Word) (law : ∀ x,x.length≤h.outLen → f x∈(TDF.eval p i pk x).support)
    (pres : Winternitz.LenPres h.outLen f) (inverse : Function.LeftInverse inv f)
    (A : Machine 2) (input : Word) :
    (machine h (TDF.paramsWord p) pk (i.machine TDF.Alg.eval) A).run input =
      (A.runWith (FDHROM.real h (fun _ => true) inv) input empty).map Prod.fst := by
  exact FDHClosedSimulator.transcript h p i pk f inv law pres inverse A input
