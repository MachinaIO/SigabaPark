import Definitions.Def_Foundations_IDBankCommit

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDBankCommit Foundations.IDHostCircuit
open Foundations.IDRequestRoute (Arg)

/-- Install the reply and new state at the requested slot in the physical verifier bank. -/
theorem solution (i : Arg) (q : W) (j : Fin i.r) (m answer next : W) (rows : List W)
    (nom : IDRepeatedHost.readSlot q=some (j,m)) (live : j.val<rows.length)
    (hw : (encodeTuple [q,encodeTuple rows,encodeTuple [answer,next]]).length ≤ i.N) :
    (commit.gate i).M.run (encodeTuple [q,encodeTuple rows,encodeTuple [answer,next]])=
      PMF.pure (encodeTuple [answer,encodeTuple (rows.set j next)]) := by
  exact IDBankCommit.execution i q j m answer next rows nom live hw
