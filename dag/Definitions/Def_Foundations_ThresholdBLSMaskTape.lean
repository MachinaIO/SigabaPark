import Definitions.Def_Foundations_ThresholdBLSCoins
import Definitions.Def_Foundations_Impl_GenericThresholdDec_KeyGen

/-! A single clocked machine runs bounded rejection independently for all mask coordinates. -/
namespace Foundations.ThresholdBLSMaskTape
open SigabaNeo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSCoins GenericThresholdSig.KeyLoop
open Probability.PMF

theorem draws {X : Type} [Finite X] (μ : PMF X) (f : X → W) (d : ℕ) :
    Threshold.seqPMF (List.replicate d (μ.map f)) =
      (pi (fun _ : Fin d => μ)).map (fun v => List.ofFn (fun j => f (v j))) := by
  induction d with
  | zero =>
    simp only [List.replicate_zero,Threshold.seqPMF,List.foldr_nil,List.ofFn_zero]
    exact (PMF.map_const ..).symm
  | succ d ih =>
    rw [pi_fin_succ,List.replicate_succ]
    simp only [Threshold.seqPMF,List.foldr_cons] at ih ⊢
    rw [PMF.bind_map,ih,PMF.map_bind]
    apply congrArg (PMF.bind μ)
    funext x
    simp [PMF.map_comp,Function.comp_def,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

variable (P : Certified.Params)
def width := P.val.q.log2+1
def header := BLSBoundedSampler.input (width P) P.val.q
def slot (x : F P) := BLSBoundedSampler.word (width P) x.val
def packet {d : ℕ} (v : Fin d → F P) :=
  MultiTapeTM.frame (header P) ++ encodeTuple (List.ofFn (fun i => slot P (v i))).reverse

noncomputable def machine (t d : ℕ) (post : Machine) :=
  batch (BLSBoundedSampler.machine (width P) t) post (header P) d

theorem scalar_run (t : ℕ) : (BLSBoundedSampler.machine (width P) t).run (header P) =
    (coordinate P t).map (slot P) := by
  rw [coordinate,PMF.map_comp]
  have val (a : Fin P.val.q) : (ThresholdBLSRoster.equiv P a).val=a.val :=
    congrArg Fin.val (ThresholdBLSSecurity.scalar_field P a)
  simpa only [Function.comp_def,slot,val,header,width] using BLSBoundedSampler.machine_fin P.val.q t

theorem run (t d : ℕ) (post : Machine) (input : W) :
    (machine P t d post).run input=(vector P t).bind (fun v : Fin d → F P => post.run (packet P v)) := by
  rw [machine,batch_run,scalar_run,draws,PMF.bind_map]
  rfl

theorem bound (t d : ℕ) (post : Machine) (input : W) (event : W → Prop) :
    survival t ^ d * prob ((uniformOfFintype (Fin d → F P)).bind
      (fun v => post.run (packet P v))) event ≤ prob ((machine P t d post).run input) event := by
  rw [run]
  simpa using ThresholdBLSCoins.event P t (fun v : Fin d → F P => post.run (packet P v)) event

structure Inputs where
  p : Certified.Params
  rounds : ℕ
  count : ℕ
  post : Machine

def size (i : Inputs) := width i.p+i.rounds+i.count+i.post.cost+(MultiTapeTM.frame (header i.p)).length
open MerkleBounds in
theorem uniform : ∃ C e : ℕ,∀ i : Inputs,(machine i.p i.rounds i.count i.post).cost ≤ C*(size i+1)^e := by
  obtain ⟨c,e,h⟩ := BLSBoundedSampler.uniform_cost
  apply GenericThresholdSig.KeyGenTape.batchCost
  · exact ⟨c,e,fun i => (h _ _).trans (by gcongr; unfold size;omega)⟩
  all_goals apply linear;intro i;unfold size;omega

theorem header_length : (MultiTapeTM.frame (header P)).length=4*width P+9 := by
  have base : (TDF.paramsWord BLSBoundedSampler.header).length=1 := by decide
  simp [header,BLSBoundedSampler.input,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,
    MultiTapeTM.length_frame,base]
  omega

theorem uniform_binary : ∃ C e : ℕ,∀ i : Inputs,(machine i.p i.rounds i.count i.post).cost ≤
    C*(width i.p+i.rounds+i.count+i.post.cost+1)^e := by
  obtain ⟨c,e,he⟩ := uniform
  refine ⟨c*10^e,e,fun i => (he i).trans ?_⟩
  rw [Nat.mul_assoc,←Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold size
  rw [header_length]
  omega

end Foundations.ThresholdBLSMaskTape
