import Definitions.Def_Foundations_FDHNativeInversion

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHNativeInversion

/-- The constructed inversion machine reads the TDP challenge, installs the bounded native host, runs the original forger and returns the actual candidate signature. -/
theorem solution (a : Config) (k : Word × Word) (hk : k∈(TDF.keyGen a.tp a.t).support) (y : Word)
    (img : y.length≤a.h.outLen) (f : Word → Word)
    (eval : ∀ x,x.length=a.h.outLen → TDF.eval a.tp a.t k.1 x=PMF.pure (f x)) :
    (machine a).run (encodeTuple [TDF.paramsWord a.tp,k.1,y]) =
    (a.A.runWith (FDHDynamicSlot.host a.h (FDHNativeSigningJournal.allowed a.p) f y)
      (encodeTuple [Signature.paramsWord a.p,k.1]) (.waiting a.j,empty)).map
      (fun r => FDHDynamicExtraction.candidate r.1) := by
  exact FDHNativeInversion.run a k hk y img f eval
