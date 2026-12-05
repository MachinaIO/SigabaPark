import Definitions.Def_Foundations_ParallelOffsetMachine
import Definitions.Def_Foundations_KeyedMachineRelay

/-! # Native PMAC0 inner-oracle handler for a canonical indexed block
The mask multiplier is fixed for the session. An accepted position is translated into
one state-preserving host call at the field offset. -/
namespace Foundations.ParallelOffsetRelay
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Turing
open ParallelOffsetMachine (W machine)
def word {p : ℕ} [NeZero p] (w : ℕ) (a : ZMod p) := toBits w a.val
theorem call {σ : Type} {p L : ℕ} [NeZero p] (w T R : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (k : ZMod p) (x : Fin L × ZMod p) (len : 2*w≤T)
    (O : Fin 1 × W → StateT σ PMF W)
    (replies : ∀ u,∀ z ∈ (O (0,word w (ParallelMaskPrime.offset index k x)) u).support,z.1.length≤R) :
    let q := word w (index x.1)++word w x.2
    Relay.FwdRuns O (KeyedMachineRelay.routine (machine w p k.val) T w R) (Inline.layout q [] [])
      (fun u => (O (0,word w (ParallelMaskPrime.offset index k x)) u).map fun z => (Inline.layout q z.1 [],z.2)) := by
  have hp := NeZero.pos p
  have size : p<2^w := by omega
  have a := index x.1
  have h := ParallelOffsetMachine.law w p k.val (word w (index x.1)) (word w x.2) (length_toBits ..) (length_toBits ..)
    hw room size k.val_lt (by rw [word,ModArith.toBits_lt_val ((index x.1).val_lt.trans size)];exact (index x.1).val_lt)
    (by rw [word,ModArith.toBits_lt_val (x.2.val_lt.trans size)];exact x.2.val_lt)
  simp only [word,ModArith.toBits_lt_val ((index x.1).val_lt.trans size),ModArith.toBits_lt_val (x.2.val_lt.trans size)] at h
  have v : (ParallelMaskPrime.offset index k x).val=(x.2.val+(index x.1).val*k.val)%p := by
    rw [ParallelMaskPrime.offset,ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]
  apply KeyedMachineRelay.call _ _ _ _ _ _ _ (by simp [word,length_toBits];omega) (by simp [word,length_toBits]) _ replies
  simpa only [word,v] using h
end Foundations.ParallelOffsetRelay
