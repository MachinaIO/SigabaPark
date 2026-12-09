import Definitions.Def_Foundations_IDPrivateRouter

open Foundations
open SigabaNeo Cslib IDHostCircuit MerkleBounds
open Foundations.IDPrivateRouter

/-- The router reads only the phase and the selected public label. Its forwarding decision is independent of every saved local verifier register. -/
theorem solution (i : Job) (ch : Fin 4) (vk q : W) (phase : Bool) (l : List W)
    (fit : (encodeTuple [q,state vk phase l]).length ≤ i.N) :
    ((decision ch).gate i).M.run (encodeTuple [q,state vk phase l]) =
      PMF.pure (IDRequestRoute.optionWord (request i ch phase q)) := by
  exact Foundations.IDPrivateRouter.run i ch vk q phase l fit
