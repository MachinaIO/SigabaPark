import Definitions.Def_Foundations_HORSTPlantedTree
/-! # Distribution of the HORST root under a planted inversion challenge -/
namespace Foundations.HORSTPlantedLaw
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree MerkleTree.MTI MerkleTree.MTQ
open MerkleTree.MTS GeneralLamport.Native RSAHashWires RSAHashStages HORSTPlantedTree
abbrev W := List Bool
theorem pipeline {α : Type} (M P H : Machine) (y : W) (mu : PMF α) (seed mid out : α → W)
    (draw : M.run y=mu.map seed) (p : ∀ t,P.run (seed t)=PMF.pure (mid t))
    (h : ∀ t,H.run (mid t)=PMF.pure (out t)) :
    (M.andThenLin (P.andThenLin H)).run y=mu.map out := by
  rw [Machine.run_andThenLin,draw,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro t _
  change (P.andThenLin H).run (seed t)=PMF.pure (out t)
  rw [Machine.run_andThenLin,p,PMF.pure_bind,h]
attribute [local irreducible] Machine.run HORSTPublicTree.rootM RedPlant.machine RSAHashStages.route Machine.andThenLin
set_option maxHeartbeats 80000 in
theorem planted (a : Config) (j : Position.Idx a) (q : Params) (k b : ℕ) (src key : W) (H : Machine)
    (depth : a.ids.length=2^q.depth) (bits : a.p.outLen=q.digestLen) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ z : W,z.length=2*q.digestLen → (f z).length=q.digestLen)
    (call : ∀ z : W,z.length=2*q.digestLen → H.run (encodeTuple [src,key,z])=PMF.pure (MultiTapeTM.frame (f z)))
    (y : W) (hy : y.length=a.p.outLen) :
    (reducer a j q k b src key H).run y=(Probability.PMF.uniformOfFintype (Hybrid.Table a)).map (fun t =>
      encodeTuple [root (HORSTPublicTree.virt q.digestLen f) q.depth ((List.ofFn (a.f ∘ Hybrid.words a t)).set j.val y)]) := by
  let ys (t : Hybrid.Table a):=(List.ofFn (a.f ∘ Hybrid.words a t)).set j.val y
  have dims (t : Hybrid.Table a) : (ys t).length=2^q.depth ∧ ∀ z∈ys t,z.length=a.p.outLen := by
    constructor
    · simpa [ys] using depth
    · intro z hz;rcases List.mem_or_eq_of_mem_set hz with h|h
      · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact a.images _ (PRF.funWord_length _)
      · simpa [h] using hy
  apply pipeline _ _ _ y _ _ (fun t => encodeTuple [adsPw (HORSTPublicTree.params q) b,key,encodeTuple (ys t)]) _ (RedPlant.machine_run a j y hy)
  · intro t;apply HORSTPlantedTree.prepare
    · have sw : ∀ z∈List.ofFn (Hybrid.words a t),z.length=a.p.outLen := by
        intro z hz;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hz;exact PRF.funWord_length _
      simp [RedTable.width,Glue.length_encodeTuple_eq _ _ sw]
    · have hh:=Glue.length_encodeTuple_eq _ _ (dims t).2
      simpa [RedTable.width,ys] using hh
  intro t
  have hc (z : W) (h : okL (HORSTPublicTree.params q).itemLen (HORSTPublicTree.params q).digestLen z=true) :=
    HORSTPublicTree.adapt (hPw (HORSTPublicTree.params q) k) src key q.digestLen H f ht call z (of_decide_eq_true h)
  have hw (z : W) (h : okL (HORSTPublicTree.params q).itemLen (HORSTPublicTree.params q).digestLen z=true) :
      (HORSTPublicTree.virt q.digestLen f z).length=(HORSTPublicTree.params q).digestLen := by
    rcases (of_decide_eq_true h : z.length=q.digestLen ∨ z.length=2*q.digestLen) with h|h
    · simp [HORSTPublicTree.virt,h,HORSTPublicTree.params]
    · simp [HORSTPublicTree.virt,show z.length≠q.digestLen by omega,hf z h,HORSTPublicTree.params]
  unfold HORSTPublicTree.rootM
  exact MTP.run_hMP (HORSTPublicTree.params q) k b _ (HORSTPublicTree.virt q.digestLen f) key key.length (by
    intro z h r hr;rw [hc z h,PMF.mem_support_pure_iff] at hr;exact hr) hw le_rfl (ys t) (dims t).1
      (fun z hz => ((dims t).2 z hz).trans bits)
end Foundations.HORSTPlantedLaw
