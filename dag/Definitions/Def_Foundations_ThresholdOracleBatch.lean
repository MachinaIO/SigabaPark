import Definitions.Def_Foundations_Impl_GenericThresholdSig_EmbeddedOracle
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_ComponentOracle

/-! # One stateful base query inside a threshold batch

The target reply is sampled once. All other components use fresh independent
local samples. The oracle state returned with the target sample stays attached
to the batch, so the next adaptive call sees the correct history.
-/
namespace Foundations.ThresholdOracleBatch
open SigabaNeo Cslib Threshold
abbrev Word := List Bool
variable {ι σ : Type} [DecidableEq ι]

noncomputable def batch (js : List ι) (j : ι) (base : PMF Word) (localReply : ι → PMF Word) :=
  seqPMF (js.map fun i => if i=j then base else localReply i)

theorem absent (js : List ι) (j : ι) (base : PMF Word) (localReply : ι → PMF Word) (hj : j ∉ js) :
    batch js j base localReply = seqPMF (js.map localReply) := by
  unfold batch
  apply congrArg seqPMF
  apply List.map_congr_left
  intro i hi
  rw [if_neg (fun (e : i=j) => hj (e ▸ hi))]

theorem one_draw (js : List ι) (j : ι) (base : PMF Word) (localReply : ι → PMF Word) (hn : js.Nodup) :
    base.bind (fun a => batch js j (PMF.pure a) localReply) = batch js j base localReply := by
  induction js with
  | nil => simp [batch,seqPMF]
  | cons i is ih =>
    have h := List.nodup_cons.mp hn
    by_cases hit : i=j
    · subst i
      simp only [batch,List.map_cons,seqPMF,List.foldr_cons,ite_true]
      change base.bind (fun a => (PMF.pure a).bind (fun x => (batch is j (PMF.pure a) localReply).map (x :: ·))) =
        base.bind (fun x => (batch is j base localReply).map (x :: ·))
      simp only [PMF.pure_bind]
      have absent' (μ : PMF Word) := absent is j μ localReply h.1
      simp only [absent']
    · simp only [batch,List.map_cons,seqPMF,List.foldr_cons,if_neg hit]
      rw [PMF.bind_comm]
      congr 1
      funext x
      change base.bind (fun a => (batch is j (PMF.pure a) localReply).map (x :: ·)) =
        (batch is j base localReply).map (x :: ·)
      rw [← PMF.map_bind,ih h.2]

noncomputable def exchange (js : List ι) (j : ι) (call : PMF (Word × σ)) (localReply : ι → PMF Word) :=
  call.bind (fun a => (batch js j (PMF.pure a.1) localReply).map (fun v => (v,a.2)))

theorem exchange_project {τ : Type} (js : List ι) (j : ι) (call : PMF (Word × σ)) (localReply : ι → PMF Word)
    (hn : js.Nodup) (project : σ → τ) (z : τ) (hz : ∀ a ∈ call.support, project a.2=z) :
    (exchange js j call localReply).map (fun r => (r.1,project r.2)) =
      (batch js j (call.map Prod.fst) localReply).map (fun v => (v,z)) := by
  rw [← one_draw js j (call.map Prod.fst) localReply hn,PMF.bind_map,exchange,PMF.map_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  rw [PMF.map_comp]
  simp only [Function.comp_def,hz a ha]

open GenericThresholdSig in
theorem sign_exchange (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens)
    (keys : Fin p.n → Key) (okKeys : ∀ i, keys i ∈ (Signature.keyGen b S).support)
    (j : Fin p.n) (m : Word) (hm : ThresholdSig.IsMsg p m) (log : List (Word × Word)) :
    let secrets := SecurityTrace.hidden j (fun i => (keys i).2)
    let order := (Finset.Icc 1 p.n).sort (· ≤ ·)
    let call := Signature.signOracle b S none (keys j).2 (0,m) log
    let draws := fun i => Signature.sign b S (share p.n (encodeTuple (List.ofFn secrets)) i) m
    (exchange order (j.val+1) call draws).map (fun r => (r.1,r.2.map Prod.fst)) =
      (ThresholdSig.signAt p I (encodeTuple (List.ofFn fun i => (keys i).2)) m (Finset.Icc 1 p.n)).map
        (fun v => (v,log.map Prod.fst ++ [m])) := by
  intro secrets order call draws
  have hb : Signature.IsMsg b m := by simpa [Signature.IsMsg,ThresholdSig.IsMsg,lens] using hm
  rw [exchange_project order (j.val+1) call draws (Finset.sort_nodup ..) _ (log.map Prod.fst ++ [m])]
  · exact congrArg (PMF.map (fun v => (v,log.map Prod.fst ++ [m])))
      (SecurityTrace.signing_projection p b S I B law lens keys okKeys j m hm log)
  · intro a ha
    simp only [call,Signature.signOracle,hb,Option.all,decide_true,ite_true,true_and,PMF.mem_support_map_iff] at ha
    obtain ⟨_,_,rfl⟩ := ha
    simp

end Foundations.ThresholdOracleBatch
