import Definitions.Def_Foundations_SigmaReplayTapeLayout

/-! End-to-end cutoff and uniform cost for the native replay queue under a
frozen-coin session recorder interface. Its invocation uses physical sampling,
two recorder runs, special extraction, and normalization on every retry. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Foundations.SigmaReplaySelectedQueue
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaSessionInitTape SigmaSessionFiberQueue SigmaSchedule
open SigmaReplayLoop SigmaReplayCutoff SigmaReplayQueue SigmaReplayClosedQueue MerkleBounds
noncomputable def extractor (x : Config) := SigmaSessionInitCost.pipeline (params x)
theorem cutoff (x : Config) (l : Layout x) (R : Recorder x l) (hp : 0<x.B) (hk : x.clock≤2^x.h) :
    busyBound (params x) R.selected (enc l) := by
  have aligned : SigmaReplayFixedWidth.Aligned (params x).base.R ((params x).width+1) := by
    unfold params SigmaReplaySelectedKernel.machine
    exact SigmaReplayFixedWidth.normalized (x.w+1) (solver x)
  have wd (k : TapeOf x × Fin x.B) : (enc l k).length=x.j := l.jobLen k.1 k.2
  have card : x.clock≤Fintype.card (Chal x.h) := by simpa [Chal] using hk
  exact bundled (C:=Chal x.h) (params x) hp card R.selected (enc l) wd aligned (density x l R)
def size (x : Config) := x.B+x.h+x.g+x.n+x.u+x.r+x.w+x.clock+x.j+x.cap+x.Q.cost+x.E.cost
theorem uniform : ∃ K d : ℕ,∀ x : Config,(extractor x).cost≤K*(size x+1)^d := by
  let i := fun x : Config => (⟨⟨x.u,x.h,x.r,x.w,x.E⟩,x.g,x.n,x.Q⟩ : SigmaReplayFrozenCost.Params)
  let r := fun x : Config => (SigmaReplayFrozen.stage x.g x.n x.u x.h x.r x.w x.Q x.E).M
  have small : Poly size (fun x => SigmaReplayFrozenCost.size (i x)) := linear (by
    intro x;dsimp [i,SigmaReplayFrozenCost.size,SigmaReplayExtractCost.size,size];omega)
  obtain ⟨A,b,H⟩ := SigmaReplayFrozenCost.uniform
  have R : Poly size (fun x => (r x).cost) :=
    (((MerkleBounds.const A).mul ((small.add (MerkleBounds.const 1)).pow b))).of_le (fun x => H (i x))
  have w : Poly size Config.w := linear (by intro x;unfold size;omega)
  obtain ⟨D,e,hd⟩ := SigmaReplayFixedWidth.uniform
  have paid := (((MerkleBounds.const D).mul ((((w.add (MerkleBounds.const 1)).add R).add (MerkleBounds.const 1)).pow e))).of_le
    (fun x => hd (x.w+1) (r x))
  have ph : Poly size Config.h := linear (by intro x;unfold size;omega)
  have pj : Poly size Config.j := linear (by intro x;unfold size;omega)
  have pcap : Poly size Config.cap := linear (by intro x;unfold size;omega)
  have pB : Poly size Config.B := linear (by intro x;unfold size;omega)
  have pclock : Poly size Config.clock := linear (by intro x;unfold size;omega)
  have p : Poly size (fun x => SigmaReplayClosedQueue.size (params x)) :=
    ((((((ph.add pj).add pcap).add paid).add pB).add w).add pclock)
  obtain ⟨V,m,hv⟩ := SigmaSessionInitCost.pipeline_uniform
  exact (((MerkleBounds.const V).mul ((p.add (MerkleBounds.const 1)).pow m))).of_le (fun x => hv (params x))
end Foundations.SigmaReplaySelectedQueue
