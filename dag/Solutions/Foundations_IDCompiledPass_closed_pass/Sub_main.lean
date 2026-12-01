import Definitions.Def_Foundations_IDCompiledPass

open SigabaNeo Cslib Foundations Foundations.IDNamedFork Foundations.IDBankRouting SigabaNeo.Inline
open Foundations.IDCompiledPass (machine)

/-- A single closed machine realizes the complete saved-coin replay pass for variable banks. -/
theorem solution {r h : ℕ} (A : Machine 1) (N : ℕ) (x b : W) (v : Fin r → C h)
    (len : (IDPairLoader.outer b x).length≤N) :
    let src := IDPairLoader.outer b x
    let val := evaluate A x b v
    (machine A N r h).run (enc (src,List.ofFn v,[]))=
      PMF.pure (pairOut val.1 (enc (src,(List.ofFn v).drop val.2.length,val.2.take r))) := by
  exact IDCompiledPass.execution A N x b v len
