import Definitions.Def_Foundations_SigmaAndABILaws

open SigabaNeo Cslib Turing MultiTapeMachine Foundations
open Foundations.SigmaAndABI

/-- Every standard AND algorithm routes its shared and paired fields to the original component calls. -/
theorem solution (A B : Interface) (pw : W) (h : ℕ) (alg : SigmaProtocol.Alg) (cs : List Cell)
    (valid : cs.map Cell.layout=spec A B h alg) :
    ((implementation A B pw.length h).machine alg).run (encodeTuple (pw::cs.map Cell.encode))=
    (finish A B h alg).M.run (encodeTuple [branchInput A.header true cs,branchInput B.header false cs]) := by
  exact Foundations.SigmaAndABI.enter A B pw h alg cs valid
