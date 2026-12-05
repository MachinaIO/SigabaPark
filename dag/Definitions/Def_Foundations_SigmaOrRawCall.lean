import Definitions.Def_Foundations_SigmaOrRawFields

namespace Foundations.SigmaOrRawCall
open SigabaNeo Cslib ShamirRoot
abbrev W := List Bool
noncomputable def invoke (p : Stage) (M : Machine) := seq p (first p.bound (SigmaParallel.stage M))
theorem pre {X : Type} (p : Stage) (M : Machine) (raw rq ctx : W)
    (D : PMF X) (reply : X → W) (arg : p.M.run raw=PMF.pure (encodeTuple [rq,ctx]))
    (law : M.run rq=D.map reply) :
    (invoke p M).M.run raw=D.map (fun z => encodeTuple [reply z,ctx]) := by
  have w := IDHostPacket.size_of_support p raw (encodeTuple [rq,ctx]) (by rw [arg];simp)
  refine (followed p (first p.bound (SigmaParallel.stage M)) raw _ arg).trans ?_
  refine (Cascade.PacketRoute.first_run p.bound (SigmaParallel.stage M) rq [ctx] w).trans ?_
  change (M.run rq).map _=_
  rw [law,PMF.map_comp];rfl
theorem post {X : Type} (a f z : Stage) (x : W) (D : PMF X) (msg mid ans : X → W)
    (h : a.M.run x=D.map msg)
    (hf : ∀ k,(msg k).length≤a.bound → f.M.run (msg k)=PMF.pure (mid k))
    (hz : ∀ k,(mid k).length≤f.bound → z.M.run (mid k)=PMF.pure (ans k)) :
    (seq a (seq f z)).M.run x=D.map ans := by
  refine (Machine.run_andThenLin a.M (seq f z).M x).trans ?_
  refine (congrArg (fun u : PMF W => u.bind (seq f z).M.run) h).trans ?_
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have m := IDHostPacket.size_of_support a x (msg k) (by rw [h];exact (PMF.mem_support_map_iff ..).mpr ⟨k,hk,rfl⟩)
  have flat := hf k m
  have n := IDHostPacket.size_of_support f (msg k) (mid k) (by rw [flat];simp)
  exact (followed f z _ _ flat).trans (hz k n)
end Foundations.SigmaOrRawCall
