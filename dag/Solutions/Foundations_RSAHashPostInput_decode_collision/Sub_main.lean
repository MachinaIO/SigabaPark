import Definitions.Def_Foundations_Impl_RSAHashPostInput

open SigabaNeo SigabaNeo.Lattices.Algo Foundations Foundations.RSAHashPostInput
open Foundations.RSAHashWords (base)

theorem solution (L B n y : ℕ) (l l' b b' : List Bool) (hl : l.length=L) (hl' : l'.length=L)
    (hb : b.length=B) (hb' : b'.length=B) :
    let w := L+3
    (machine L B).run (encodeTuple [encodeTuple [l++b,l'++b'],toBits w n ++ toBits w y]) =
      PMF.pure (toBits w n ++ toBits w y ++ toBits w (base l) ++ toBits w (base l') ++ b ++ b') := by
  exact run_machine L B n y l l' b b' hl hl' hb hb'
