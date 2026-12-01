import Definitions.Def_Foundations_FDHCacheRequest

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHRuntimePhaseLaw FDHROM FDHCacheRequest

/-- The native request builder emits the exact phase transition packet after keyed forward evaluation, including rejection, cache hits, fresh preimages and the public pivot test. -/
theorem solution (a : Args) (h : ROM.Params) (allow : Word → Bool) (f : Word → Word)
    (src y : Word) (q : Fin 2 × Word) (s : Store) (v : Word)
    (op : a.pub=isPublic q)
    (domain : HasLen a.lens q.2 ↔ q.2.length≤h.maxInput ∧ (isPublic q=true ∨ allow q.2=true))
    (fit : (packet f src y q.2 s v).length≤a.B) :
    (machine a).run (packet f src y q.2 s v)=PMF.pure (request h allow f y q s v) := by
  exact FDHCacheRequest.run a h allow f src y q s v op domain fit
