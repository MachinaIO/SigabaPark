import Definitions.Def_Foundations_ThresholdDecAdaptive

/-! # Joint target ciphertext, AD and base history in adaptive CCA challenges -/
namespace Foundations.GenericThresholdDecC.Adaptive
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word)
open GenericThresholdDec (words sp)

theorem selected {n : ℕ} (j : Fin n) (c : Word) (draws : Fin n → PMF Word) (vec : List Word)
    (hc : vec ∈ (ThresholdOracleBatch.batch (List.finRange n) j (PMF.pure c) draws).support) :
    vec.getD j []=c := by
  let fs := (List.finRange n).map (fun i => if i=j then PMF.pure c else draws i)
  have len : fs.length=n := by simp [fs]
  let r : Fin fs.length := ⟨j.val,by rw [len];exact j.isLt⟩
  have hr := (GenericThresholdDec.seq_get fs vec hc).2 r
  have idx : (List.finRange n)[r.val]'(by simpa [fs] using r.isLt)=j := by
    apply Fin.ext; simp [r]
  have law : fs[r.val] = PMF.pure c := by simp [fs,List.getElem_map,idx,r]
  change vec.getD r.val [] ∈ fs[r.val].support at hr
  rw [law,PMF.mem_support_pure_iff] at hr
  exact hr

theorem sampled_batch (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k : ℕ)
    (j : Fin p.n) (L : Finset ℕ) (honest : j.val+1 ∉ L) (pk d w : Word) (bit : Bool) :
    let msg := encodeTuple [d,share p.n w (j+1)]
    let zero := encodeTuple [d,Hybrid.fill k]
    ThresholdOracleBatch.batch (List.finRange p.n) j
      (PKE.enc b E (share p.n pk (j+1)) (if bit then zero else msg)) (locals p b E j k L pk d w) =
      Hybrid.batch p b E pk d (fun i => Hybrid.component k (if bit then j.val+1 else j.val) L i (share p.n w i)) := by
  intro msg zero
  rw [← Hybrid.adjacent_batch]
  unfold Hybrid.challengeBatch ThresholdOracleBatch.batch
  apply congrArg seqPMF
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro i _
  dsimp only
  by_cases h : i=j
  · subst i; simp [honest,msg,zero]
  · have ne : i.val+1 ≠ j.val+1 := fun e => h (Fin.ext (by omega))
    have neq : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h,ne,neq,locals]

theorem encrypt_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (honest : j.val+1 ∉ L) (pk sk m d : Word)
    (hm : ThresholdDec.IsMsg p m) (bit : Bool) (log : Hybrid.ChallengeLog)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k)
    (legal : ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support,
      PKE.IsMsg b (encodeTuple [d,share p.n w (j+1)])) :
    encrypt p b S E k j L pk m d (PKE.ccaOracle b E false bit (share p.n pk (j+1)) sk) log (log.map Prod.fst) =
    (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w =>
      (Hybrid.batch p b E pk d (fun i => Hybrid.component k (if bit then j.val+1 else j.val) L i (share p.n w i))).map
        (fun cs => (encodeTuple cs,log++[(cs.getD j [],d)],log.map Prod.fst++[cs.getD j []]))) := by
  unfold encrypt
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  let pkj := share p.n pk (j+1)
  let msg := encodeTuple [d,share p.n w (j+1)]
  let zero := encodeTuple [d,Hybrid.fill k]
  let μ := PKE.enc b E pkj (if bit then zero else msg)
  let draws := locals p b E j k L pk d w
  let bs := fun (u : PMF Word) => ThresholdOracleBatch.batch (List.finRange p.n) j u draws
  let post := fun cs : List Word => (encodeTuple cs, log++[(cs.getD j [],d)],log.map Prod.fst++[cs.getD j []])
  have call : PKE.ccaOracle b E false bit pkj sk (PKE.encOp,encodeTuple [msg,zero]) (log.map Prod.fst) =
      μ.map (fun c => (c,log.map Prod.fst++[c])) := by
    simp only [PKE.ccaOracle,ite_true,Bool.false_eq_true,false_and,ite_false,msg,zero,
      Hybrid.encrypt_component p b S E k width m d w pkj hm hw j (legal w hw) bit]
    rfl
  rw [← sampled_batch p b E k j L honest pk d w bit]
  change ((ThresholdOracleBatch.exchange (List.finRange p.n) j
    (PKE.ccaOracle b E false bit pkj sk (PKE.encOp,encodeTuple [msg,zero]) _) draws).map _) = (bs μ).map post
  rw [ThresholdOracleBatch.exchange,call,PMF.bind_map,PMF.map_bind]
  rw [show bs μ = μ.bind (fun c => bs (PMF.pure c)) from
    (ThresholdOracleBatch.one_draw _ _ _ _ (List.nodup_finRange _)).symm,PMF.map_bind]
  apply congrArg
  funext c
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro cs hs
  have eq := selected j c draws cs hs
  dsimp only [post,Function.comp_apply]
  rw [eq]

end Foundations.GenericThresholdDecC.Adaptive
