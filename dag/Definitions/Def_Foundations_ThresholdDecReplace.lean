import Definitions.Def_Foundations_ThresholdDecCipherBatch
import Definitions.Def_Foundations_ThresholdSplice

/-! # Replacing the target ciphertext in a full auxiliary encryption batch -/
namespace Foundations.ThresholdDecReplace
open SigabaNeo Cslib
open GenericThresholdSig (Word)
variable {ι τ : Type} [DecidableEq ι]

private theorem replace_at (l r : List (PMF Word)) (dummy : PMF Word) (a : Word) :
    (Threshold.seqPMF (l++dummy::r)).map (fun cs => cs.set l.length a) =
    Threshold.seqPMF (l++PMF.pure a::r) := by
  induction l with
  | nil =>
    simp [Threshold.seqPMF,PMF.pure_bind,PMF.map_bind,PMF.map_comp,Function.comp_def]
  | cons x l ih =>
    simp only [List.cons_append,Threshold.seqPMF,List.foldr_cons,PMF.map_bind,PMF.map_comp,List.length_cons,
      Function.comp_def,List.set_cons_succ] at ih ⊢
    apply congrArg;funext z
    exact (PMF.map_comp _ _ _).symm.trans (congrArg (PMF.map (z :: ·)) ih)

theorem exchange (l r : List ι) (j : ι) (hl : j∉l) (hr : j∉r)
    (O : PMF (Word × τ)) (D : ι → PMF Word) :
    (Threshold.seqPMF ((l++j::r).map D)).bind (fun cs =>
      O.map (fun a => (cs.set l.length a.1,a.2))) =
      ThresholdOracleBatch.exchange (l++j::r) j O D := by
  unfold ThresholdOracleBatch.exchange
  simp only [PMF.map]
  rw [PMF.bind_comm]
  apply congrArg;funext a

  have repl := replace_at (l.map D) (r.map D) (D j) a.1
  rw [List.length_map] at repl
  have aux (v : List ι) (h : j∉v) :
      v.map (fun i => if i=j then PMF.pure a.1 else D i)=v.map D := by
    apply List.map_congr_left;intro i hi;simp [show i≠j from fun e => h (e ▸ hi)]
  unfold ThresholdOracleBatch.batch
  simp only [List.map_append,List.map_cons,ite_true,aux l hl,aux r hr]
  simpa only [PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_bind,PMF.pure_bind] using congrArg (PMF.map (fun cs => (cs,a.2))) repl

theorem fin_exchange {n : ℕ} (j : Fin n) (O : PMF (Word × τ)) (D : Fin n → PMF Word) :
    (Threshold.seqPMF (List.ofFn D)).bind (fun cs => O.map (fun a => (cs.set j a.1,a.2))) =
      ThresholdOracleBatch.exchange (List.finRange n) j O D := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (List.mem_finRange j)
  have nd := List.nodup_finRange n
  rw [e,List.nodup_append] at nd
  have hl : j∉l := fun hj => nd.2.2 j hj j (by simp) rfl
  have hr := (List.nodup_cons.mp nd.2.1).1
  have hn := congrArg List.length e
  simp only [List.length_finRange,List.length_append,List.length_cons] at hn
  have hlt : l.length<n := by omega
  have eqn := congrArg (fun v : List (Fin n) => v[l.length]?) e
  simp [List.getElem?_eq_getElem (by simpa using hlt : l.length<(List.finRange n).length),
    List.getElem?_append] at eqn
  have idx : l.length=j.val := congrArg Fin.val eqn
  rw [List.ofFn_eq_map,e,←idx]
  exact exchange l r j hl hr O D

open GenericThresholdDecC in
theorem challenge {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word)
    (host : Adaptive.Host τ) (log : Hybrid.ChallengeLog) (s : τ) :
    Adaptive.encrypt p b S E k j L pk m d host log s =
    (SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S m).bind (fun w =>
      (Hybrid.batch p b E pk d (fun i => Hybrid.component k j L i (Threshold.share p.n w i))).bind (fun cs =>
        (host (PKE.encOp,encodeTuple [encodeTuple [d,Threshold.share p.n w (j+1)],encodeTuple [d,Hybrid.fill k]]) s).map
          (fun a => let v := cs.set j a.1; (encodeTuple v,log++[(v.getD j [],d)],a.2)))) := by
  unfold Adaptive.encrypt
  apply congrArg;funext w
  dsimp only
  rw [← fin_exchange,PMF.map_bind]
  simp only [Hybrid.batch,PMF.map_comp,Function.comp_def]
  rfl

end Foundations.ThresholdDecReplace
