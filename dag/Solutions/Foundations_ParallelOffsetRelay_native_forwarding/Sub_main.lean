import Definitions.Def_Foundations_ParallelOffsetRelay

open Foundations
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Turing
open ParallelOffsetMachine (W machine)
open Foundations.ParallelOffsetRelay

theorem solution {σ : Type} {p L : ℕ} [NeZero p] (w T R : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (k : ZMod p) (x : Fin L × ZMod p) (len : 2*w≤T)
    (O : Fin 1 × W → StateT σ PMF W)
    (replies : ∀ u,∀ z ∈ (O (0,word w (ParallelMaskPrime.offset index k x)) u).support,z.1.length≤R) :
    let q := word w (index x.1)++word w x.2
    Relay.FwdRuns O (KeyedMachineRelay.routine (machine w p k.val) T w R) (Inline.layout q [] [])
      (fun u => (O (0,word w (ParallelMaskPrime.offset index k x)) u).map fun z => (Inline.layout q z.1 [],z.2)) := by
  exact Foundations.ParallelOffsetRelay.call w T R hw room index k x len O replies
