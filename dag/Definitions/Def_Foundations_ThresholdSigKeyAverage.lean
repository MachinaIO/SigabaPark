import Definitions.Def_Foundations_ThresholdSigHonestRun

/-! # Averaging over auxiliary signing keys and the ordinary challenge key -/
namespace Foundations.GenericThresholdSig.Adaptive
open SigabaNeo Cslib Threshold SecurityTrace ThresholdOracleProjection

def publicView (pre post : List Key) (vk : Word) : Word :=
  encodeTuple (pre.map Prod.fst ++ vk :: post.map Prod.fst)

def auxiliarySecrets (pre post : List Key) : Word :=
  encodeTuple (pre.map Prod.snd ++ [] :: post.map Prod.snd)

open Classical in
noncomputable def embeddedWin (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B : ℕ) (j : Fin p.n) (A : Machine 2) (pre post : List Key) (target : Key) :=
  let pk := publicView pre post target.1
  (A.runWith (handler p b S j pk (auxiliarySecrets pre post) (Signature.signOracle b S none target.2))
      (ThresholdSig.paramsWord p) (.fresh,[])).map (fun r =>
    decide (extracted p b S B (j.val+1) pk (observe (fun s => alive (view s)) r)))

private theorem erase_at {n : ℕ} (j : Fin n) (pre post : List Key) (target : Key)
    (hlen : pre.length=j.val) (hl : (pre ++ target :: post).length=n)
    (f : Fin n → Key) (h : List.ofFn f=pre ++ target :: post) :
    List.ofFn (hidden j fun i => (f i).2) = pre.map Prod.snd ++ [] :: post.map Prod.snd := by
  have proj : (List.ofFn f).map Prod.snd = (pre ++ target :: post).map Prod.snd := congrArg _ h
  rw [List.map_ofFn] at proj
  have eq : List.ofFn (hidden j fun i => (f i).2) =
      (List.ofFn (fun i => (f i).2)).set j.val [] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_ofFn,List.getElem_set,SecurityTrace.hidden]
      split <;> split <;> simp_all [Fin.ext_iff]
  rw [eq,← Function.comp_def,proj,List.map_append,List.map_cons,List.set_append]
  simp [hlen]

open Classical in
theorem key_average (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens)
    (A : Machine 2) (j : Fin p.n) :
    (experiment p I A).map (fun y => decide (good p b S B (j.val+1) y)) =
      (iid (Signature.keyGen b S) j.val).bind (fun pre =>
        (iid (Signature.keyGen b S) (p.n-j.val-1)).bind (fun post =>
          (Signature.keyGen b S).bind (embeddedWin p b S B j A pre post))) := by
  let μ := Signature.keyGen b S
  rw [embedded_experiment p b S I B law A j,PMF.map_bind]
  simp only [PMF.map_bind]
  rw [PMF.bind_comm μ (iid μ j.val)]
  apply Probability.PMF.bind_congr_on_support
  intro pre hpre
  rw [PMF.bind_comm μ (iid μ (p.n-j.val-1))]
  apply Probability.PMF.bind_congr_on_support
  intro post hpost
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  obtain ⟨ha,hk⟩ := iid_support μ _ pre hpre
  obtain ⟨hb,hs⟩ := iid_support μ _ post hpost
  let ks := pre ++ z :: post
  have hn : ks.length=p.n := by simp [ks,ha,hb];omega
  let f := fun i : Fin p.n => ks[i.val]'(by rw [hn];exact i.isLt)
  have hf : List.ofFn f=ks := by
    apply List.ext_getElem <;> simp [hn,f]
  have mem (i : Fin p.n) : f i ∈ μ.support := by
    have hmem : f i ∈ ks := List.getElem_mem _
    rcases List.mem_append.mp hmem with l | r
    · exact hk _ l
    · rcases List.mem_cons.mp r with e | h
      · exact e ▸ hz
      · exact hs _ h
  have hj : f j=z := by simp [f,ks,List.getElem_append_right,ha]
  have sec : List.ofFn (fun i => (f i).2) = ks.map Prod.snd := by rw [← hf,List.map_ofFn];rfl
  have hide := erase_at j pre post z ha hn f hf
  have he := fixed_key_success p b S I B law lens f mem j A (publicView pre post z.1)
  dsimp only at he
  rw [sec,hide,hj] at he
  simpa [pack,ks,embeddedWin,auxiliarySecrets,publicView] using he

end Foundations.GenericThresholdSig.Adaptive
