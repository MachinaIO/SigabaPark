import Definitions.Def_Foundations_FDHBoundedPort

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHRuntimePhase FDHCacheCapacity FDHBoundedPort

/-- The native signing and hashing ports realize the saturated adaptive inversion oracle and rebuild its complete runtime state after every call. -/
theorem solution (a : FDHCompiledCache.Args) (q : Fin 2 × Word) (s : Store) (pk y : Word) (f : Word → Word)
    (ok : Valid a.h a.N s) (op : a.pub=FDHROM.isPublic q)
    (eval : ∀ x,x.length=a.h.outLen →
      (a.M.run (encodeTuple [TDF.paramsWord a.tp,pk,x])).map StreamCipher.dec1=PMF.pure (f x))
    (fit : (encodeTuple [q.2,FDHCacheController.record (encodeTuple [Signature.paramsWord a.p,pk]) y a.N s]).length≤a.B) :
    let src := encodeTuple [Signature.paramsWord a.p,pk]
    let store := FDHCacheController.record src y a.N s
    (machine a).run (encodeTuple [q.2,store])=
      (capped a.h (FDHNativeSigningJournal.allowed a.p) f y a.N q s).map
        (fun r => encodeTuple [r.1,FDHCacheController.record src y a.N r.2]) := by
  exact FDHBoundedPort.run a q s pk y f ok op eval fit
