import Definitions.Def_Foundations_ThresholdDecAdaptiveHistory

/-! # Full-vector decryption and preservation of the challenge witness -/
namespace Foundations.GenericThresholdDecC.Adaptive
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word)
open GenericThresholdDec (words sp)

noncomputable def rawOpen (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (secrets : Fin p.n → Word) (c d : Word) :=
  let cap := PKE.cost (base b E)
  if VectorGuard.check p.n cap c then
    (seqPMF (List.ofFn fun i => (PKE.dec b E (secrets i) (part p cap c i)).map (untag b d))).map encodeTuple
  else PMF.pure (encodeTuple (List.replicate p.n ([] : Word)))

theorem decrypt_law (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (j : Fin p.n) (pk : Word) (secrets : Fin p.n → Word) (c d : Word)
    (hc : PKE.Correct b E) (hk : (pk,secrets j) ∈ (PKE.keyGen b E).support) (bit : Bool)
    (log : Hybrid.ChallengeLog) (hw : Hybrid.Witnessed b E pk log) (fresh : d ∉ log.map Prod.snd) :
    decrypt p b E j (GenericThresholdSig.SecurityTrace.hidden j secrets) c d
      (PKE.ccaOracle b E false bit pk (secrets j)) log (log.map Prod.fst) =
    (rawOpen p b E secrets c d).map (fun v => (v,log.map Prod.fst)) := by
  unfold decrypt rawOpen
  dsimp only
  split
  · let cap := PKE.cost (base b E)
    let μ := (PKE.dec b E (secrets j) (part p cap c j)).map (untag b d)
    let draws := fun i => (PKE.dec b E (GenericThresholdSig.SecurityTrace.hidden j secrets i) (part p cap c i)).map (untag b d)
    rw [ThresholdOracleBatch.exchange,target_law _ _ hc _ _ _ _ hk bit log hw fresh,PMF.bind_map,PMF.map_bind]
    change (μ.bind (fun a => ((ThresholdOracleBatch.batch _ j (PMF.pure a) draws).map (fun v => (v, log.map Prod.fst))).map _)) = _
    simp only [PMF.map_comp,Function.comp_def]
    rw [← PMF.map_bind,ThresholdOracleBatch.one_draw _ _ _ _ (List.nodup_finRange _)]
    apply congrArg
    unfold ThresholdOracleBatch.batch
    apply congrArg seqPMF
    rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    by_cases h : i=j
    · subst i;simp [μ,cap]
    · simp [h,draws,GenericThresholdSig.SecurityTrace.hidden,cap]
  · rw [PMF.pure_map]

theorem component_support (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (pk d : Word) (f : ℕ → Word) (vec : List Word) (hv : vec ∈ (Hybrid.batch p b E pk d f).support) (i : Fin p.n) :
    vec.getD i [] ∈ (PKE.enc b E (share p.n pk (i+1)) (encodeTuple [d,f (i+1)])).support := by
  let fs := List.ofFn (fun l : Fin p.n => PKE.enc b E (share p.n pk (l+1)) (encodeTuple [d,f (l+1)]))
  let a : Fin fs.length := ⟨i.val,by simpa [fs] using i.isLt⟩
  have h := (GenericThresholdDec.seq_get fs vec hv).2 a
  change vec.getD i.val [] ∈ fs[a.val].support at h
  simpa [fs,a] using h

theorem retained (b : PKE.Params) (E : Impl PKE.sig) (pk c d x : Word) (log : Hybrid.ChallengeLog)
    (wit : Hybrid.Witnessed b E pk log) (legal : PKE.IsMsg b (encodeTuple [d,x]))
    (support : c ∈ (PKE.enc b E pk (encodeTuple [d,x])).support) :
    Hybrid.Witnessed b E pk (log++[(c,d)]) := by
  intro u v h
  simp only [List.mem_append,List.mem_singleton] at h
  rcases h with old | new
  · exact wit u v old
  · cases new; exact ⟨x,legal,support⟩

end Foundations.GenericThresholdDecC.Adaptive
