import Definitions.Def_Foundations_SigmaAdaptiveQueueCost

/-! The first reached transition of the original native prover supplies each job's
private prefix. The selected verifier index supplies its challenge prefix.
The original transcript payload is carried unchanged through every fresh trial. -/
namespace Foundations.SigmaAdaptiveHandoff
open SigabaNeo Cslib IDNamedFork SigmaAdaptiveStop SigmaAdaptiveQueue SigmaSessionInitTape SigmaReplayTapeLayout
def rowOf {B h : ℕ} (i : Config) (A : Machine 1) (x coins : W) (v : Fin B → C h) (j : Fin B) (flag : Bool) (r : W) : Row :=
  let z := row A x coins v j flag
  (z.1,encodeTuple [z.2,r])
theorem selected_run {B h : ℕ} (i : Config) (A : Machine 1) (x coins : W) (v : Fin B → C h) (j : Fin B)
    (flag : Bool) (r : W) (k : ℕ) (cg : coins.length=i.g) (nw : B*h=i.n) (rw : r.length=i.record)
    (hit : stop A x coins v j=some k) :
    (sample i).run (rowOf i A x coins v j flag r).2=
      (uniformWord i.g).bind fun c => (uniformWord i.n).map fun d =>
        encodeTuple [SigmaAdaptiveSplice.tapes i.g i.n (coins.take k) (prior v j) c d,r] := by
  simp only [rowOf,row,hit,cg,nw]
  apply sample_run
  · rw [←cg];simp
  · unfold prior
    exact (List.length_take_le ..).trans (nw ▸ Nat.mul_le_mul_right h j.isLt.le)
  · exact rw
theorem run {h : ℕ} (i : Config) (A : Machine 1) (x coins : W) (v : Fin i.B → C h) (flags : Fin i.B → Bool)
    (records : Fin i.B → W) (positive : 0 < i.B) (cg : coins.length=i.g) (nw : i.B*h=i.n) (sizes : ∀ j,(records j).length=i.record) :
    let xs := List.ofFn fun j => rowOf i A x coins v j (flags j) (records j)
    (driver i).run (inp xs)=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot i) i.a (kernel i)) i.K
        (SigmaSessionQueue.load i.B (slot i) i.a (selected xs))).map SigmaReplayQueue.pack := by
  intro xs
  apply SigmaAdaptiveQueue.run i positive xs (by simp [xs])
  intro r hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  simp only [rowOf,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.length_append,Turing.MultiTapeTM.length_frame,List.length_nil,
    rowWidth,sizes,cg,nw,slot]
  omega
end Foundations.SigmaAdaptiveHandoff
