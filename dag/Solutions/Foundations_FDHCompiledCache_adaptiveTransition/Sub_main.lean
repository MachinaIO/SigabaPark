import Definitions.Def_Foundations_FDHCompiledCache

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHRuntimePhase FDHRuntimePhaseLaw FDHCacheCapacity FDHCompiledCache FDHNativeSigningJournal

/-- The local tape handler uses the runtime public key for TDP evaluation and realizes both adaptive FDH ports up to their observable reply, updated phase and root cache. -/
theorem solution (a : Args) (q : Fin 2 × Word) (s : Store) (pk y : Word) (f : Word → Word)
    (ok : Valid a.h a.N s) (op : a.pub=FDHROM.isPublic q)
    (eval : ∀ x,x.length=a.h.outLen →
      (a.M.run (encodeTuple [TDF.paramsWord a.tp,pk,x])).map StreamCipher.dec1=PMF.pure (f x))
    (fit : (encodeTuple [q.2,FDHRuntimeLookup.store (encodeTuple [Signature.paramsWord a.p,pk]) y
      (tagP s.1) (dataP s.1) (ROMKDF.CacheEncoding.cache s.2)]).length≤a.B) :
    let src := encodeTuple [Signature.paramsWord a.p,pk]
    let input := encodeTuple [q.2,FDHRuntimeLookup.store src y (tagP s.1) (dataP s.1) (ROMKDF.CacheEncoding.cache s.2)]
    (machine a).run input=(FDHDynamicSlot.host a.h (allowed a.p) f y q s).map observe := by
  exact FDHCompiledCache.run a q s pk y f ok op eval fit
