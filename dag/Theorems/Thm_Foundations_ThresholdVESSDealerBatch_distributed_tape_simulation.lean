import Definitions.Def_Foundations_ThresholdVESSDealerBatch

open Foundations Foundations.ThresholdVESSDealerBatch
open SigabaNeo Cslib Cslib.Probability MerkleBounds ThresholdVESSFullTape
open ThresholdVESSFullCost (Inputs)
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)

/-- A single tape simulates the encoded list of dealer proofs and calls the observer with additive finite-precision loss. -/
theorem Foundations.ThresholdVESSDealerBatch.distributed_tape_simulation (w b t L : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (boards : List (Slot (N:=N) (k:=k) (d:=d) H (q:=q))) (observer : Machine)
    (fit : (encodeTuple (boards.map (packet H g pk w b))).length≤L) :
    CloseTo ((batch ⟨⟨q,P,N,k,d,w,b,t,x⟩,L,boards.length,observer⟩).run
      (encodeTuple (boards.map (packet H g pk w b))))
      ((Threshold.seqPMF (boards.map (ideal H g pk x w b))).bind (fun ws => observer.run (encodeTuple ws)))
      (boards.length*((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t))) := by
  sorry
