import Definitions.Def_Foundations_SigmaReplayJobCost
import Definitions.Def_Foundations_SigmaReplaySelectedQueue

/-! Complete bounded queue from the first run's challenge tape and selected
bitmap. The initializer manufactures the frozen-coin jobs on tape. -/
namespace Foundations.SigmaReplayInitialized
open SigabaNeo Cslib SigmaReplaySelectedKernel SigmaReplayTapeLayout SigmaReplayJobPreparation SigmaReplaySelectedQueue
open SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff SigmaSchedule MerkleBounds
noncomputable def machine (x : Config) (c : ℕ) := (prep x.B x.h c).M.andThenLin (extractor x)
theorem timeout (x : Config) (coins : Word) (g : x.g=x.B+coins.length) (n : x.n=x.B*x.h)
    (jl : x.j=2*(x.g+x.n)+4) (cap : x.g≤x.cap ∧ x.n≤x.cap ∧ x.h≤x.cap)
    (R : Recorder x (layout x coins g n jl cap)) (positive : 0<x.B) (budget : x.clock≤2^x.h) :
    avg (fun t => (x.clock*mean ((machine x coins.length).run (packet coins R.selected t))
      (fun w => busy (decode (encodeTuple [w])))).toReal) ≤ 2*x.B := by
  have h := SigmaReplaySelectedQueue.cutoff x _ R positive budget
  apply le_trans (le_of_eq (avg_congr ?_)) h
  intro t
  rw [machine,Machine.run_andThenLin,SigmaReplayJobPreparation.law x coins g n jl cap R.selected t,PMF.pure_bind]
  unfold extractor
  rfl
theorem uniform : ∃ K d : ℕ,∀ x c,(machine x c).cost≤K*(SigmaReplaySelectedQueue.size x+c+1)^d := by
  let z := fun a : Config × ℕ => SigmaReplaySelectedQueue.size a.1+a.2
  have s : Poly z (fun a => SigmaReplaySelectedQueue.size a.1) := linear (by intro a;dsimp [z];omega)
  have prepSize : Poly z (fun a => a.1.B+a.1.h+a.2) := linear (by intro a;dsimp [z,SigmaReplaySelectedQueue.size];omega)
  obtain ⟨C,d,hc⟩ := SigmaReplayJobCost.uniform
  have first := (((MerkleBounds.const C).mul ((prepSize.add (MerkleBounds.const 1)).pow d))).of_le
    (fun a => hc a.1.B a.1.h a.2)
  obtain ⟨V,e,hv⟩ := SigmaReplaySelectedQueue.uniform
  have second := (((MerkleBounds.const V).mul ((s.add (MerkleBounds.const 1)).pow e))).of_le (fun a => hv a.1)
  have both := (((MerkleBounds.const 500000).mul first).mul second).of_le
    (fun a => Machine.cost_andThenLin_le_mul (prep a.1.B a.1.h a.2).M (extractor a.1))
  obtain ⟨K,m,H⟩ := both
  exact ⟨K,m,fun x c => H (x,c)⟩
end Foundations.SigmaReplayInitialized
