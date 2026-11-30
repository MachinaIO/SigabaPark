import Definitions.Def_Foundations_ThresholdDecAdaptiveOpen

/-! # The CCA simulator's complete adaptive run on honest target branches -/
namespace Foundations.GenericThresholdDecC.Adaptive
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word)
open GenericThresholdDec (words sp)

noncomputable def idealEnc (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk : Word) (bit : Bool)
    (L : Finset ℕ) (m d : Word) (log : Hybrid.ChallengeLog) (_ : List Word) :=
  (SecretSharing.share (Z:=words) (sp p) S m).bind fun w =>
    (Hybrid.batch p b E pk d (fun i => Hybrid.component k (if bit then j.val+1 else j.val) L i (share p.n w i))).map
      (fun cs => (encodeTuple cs,log++[(cs.getD j [],d)],log.map Prod.fst++[cs.getD j []]))

noncomputable def ideal (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk encodedSecrets : Word) (secrets : Fin p.n → Word)
    (outerBit baseBit : Bool) :=
  route p j pk encodedSecrets outerBit (idealEnc p b S E k j pk baseBit)
    (fun c d log _ => (rawOpen p b E secrets c d).map (fun v => (v,log.map Prod.fst)))

def Valid (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (pk : Word)
    (j : Fin p.n) (s : Private × List Word) :=
  s.2=s.1.2.map Prod.fst ∧ Hybrid.Witnessed b E (share p.n pk (j+1)) s.1.2 ∧
    ∀ L, s.1.1=.active L → j.val+1 ∉ L

def Domain (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) :=
  ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
    ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support, ∀ i : Fin p.n,
      PKE.IsMsg b (encodeTuple [d,share p.n w (i+1)])

theorem step_equal (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk encSK : Word) (secrets : Fin p.n → Word) (outerBit bit : Bool)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S)
    (hc : PKE.Correct b E) (hk : (share p.n pk (j+1),secrets j) ∈ (PKE.keyGen b E).support)
    (q : Fin 3 × Word) (s : Private × List Word) (hs : Valid p b E pk j s) :
    handler p b S E k j pk encSK (GenericThresholdSig.SecurityTrace.hidden j secrets) outerBit
      (PKE.ccaOracle b E false bit (share p.n pk (j+1)) (secrets j)) q s =
      ideal p b S E k j pk encSK secrets outerBit bit q s := by
  unfold handler ideal route
  dsimp only
  split
  · rfl
  · split
    · next L phase =>
        simp only [phase]
        split
        · split
          · next a b' d eq =>
              split
              · next good =>
                  have hm : ThresholdDec.IsMsg p (if outerBit then b' else a) := by
                    cases outerBit <;> simp [good.1,good.2.1]
                  rw [hs.1,encrypt_law _ _ _ _ _ _ _ (hs.2.2 L phase) _ _ _ _ hm bit _ width
                    (fun w hw => legal _ _ hm good.2.2.2 w hw j)]
                  rfl
              · rfl
          · rfl
        · split
          · next c d eq =>
              split
              · next good =>
                  rw [hs.1,decrypt_law _ _ _ _ _ _ _ _ hc hk bit _ hs.2.1 good.2]
              · rfl
          · rfl
    · rfl

theorem enc_preserves (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk : Word) (bit : Bool) (L : Finset ℕ) (m d : Word)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d) (honest : j.val+1 ∉ L)
    (log : Hybrid.ChallengeLog) (host : List Word) (wit : Hybrid.Witnessed b E (share p.n pk (j+1)) log)
    (y : Word × Hybrid.ChallengeLog × List Word) (hy : y ∈ (idealEnc p b S E k j pk bit L m d log host).support) :
    Valid p b E pk j ((.active L,y.2.1),y.2.2) := by
  obtain ⟨w,hw,h⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  refine ⟨by simp,?_,by intro L' h;cases h;exact honest⟩
  apply retained b E _ _ d _ log wit _ (component_support _ _ _ _ _ _ _ hcs j)
  have hm' := legal m d hm hd w hw j
  have eq := Hybrid.query_lengths p S k width m d hm w hw j
  have hf : PKE.IsMsg b (encodeTuple [d,Hybrid.fill k]) := by
    unfold PKE.IsMsg HasLen at hm' ⊢;rwa [← eq]
  unfold Hybrid.component
  cases bit <;> simp [honest, hm', hf]

theorem ideal_keeps (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk encSK : Word) (secrets : Fin p.n → Word) (outerBit bit : Bool)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S)
    (q : Fin 3 × Word) (s : Private × List Word) (hs : Valid p b E pk j s)
    (y : Word × Private × List Word) (hy : y ∈ (ideal p b S E k j pk encSK secrets outerBit bit q s).support) :
    Valid p b E pk j y.2 := by
  unfold ideal route at hy
  dsimp only at hy
  split at hy
  · split at hy
    · next L phase =>
        split at hy
        · split at hy
          · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
            exact ⟨hs.1,hs.2.1,by intro _ h;cases h⟩
          · next hn =>
              obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
              exact ⟨hs.1,hs.2.1,by intro _ h;cases h;exact hn⟩
        · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs
  · split at hy
    · next L phase =>
        split at hy
        · split at hy
          · next a b' d eq =>
              split at hy
              · next good =>
                  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
                  exact enc_preserves _ _ _ _ _ _ _ _ _ _ _ width legal
                    (by cases outerBit <;> simp [good.1,good.2.1]) good.2.2.2
                    (hs.2.2 _ phase) _ _ hs.2.1 v hv
              · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs
          · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs
        · split at hy
          · split at hy
            · obtain ⟨_,hh,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
              obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
              exact ⟨rfl,hs.2⟩
            · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs
          · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact hs

theorem run_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk encSK : Word) (secrets : Fin p.n → Word) (outerBit bit : Bool)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S)
    (hc : PKE.Correct b E) (hk : (share p.n pk (j+1),secrets j) ∈ (PKE.keyGen b E).support)
    (A : Machine 3) :
    A.runWith (handler p b S E k j pk encSK (GenericThresholdSig.SecurityTrace.hidden j secrets) outerBit
      (PKE.ccaOracle b E false bit (share p.n pk (j+1)) (secrets j))) (ThresholdDec.paramsWord p) ((.fresh,[]),[]) =
      A.runWith (ideal p b S E k j pk encSK secrets outerBit bit) (ThresholdDec.paramsWord p) ((.fresh,[]),[]) := by
  symm
  apply CSKit.runWith_congr_inv _ _ (Valid p b E pk j) _ (A.machine.runOracle A.time _) _
  · exact ⟨rfl,⟨by simp [Hybrid.Witnessed],by intro _ h;cases h⟩⟩
  · intro s hs q
    exact ⟨(step_equal p b S E k j pk encSK secrets outerBit bit width legal hc hk q s hs).symm,
      ideal_keeps p b S E k j pk encSK secrets outerBit bit width legal q s hs⟩

/-- Erasing the target secret before any adversarial query preserves every setup reply. -/
theorem route_hidden {τ : Type} (p : ThresholdDec.Params) (j : Fin p.n) (pk : Word)
    (secrets : Fin p.n → Word) (outerBit : Bool)
    (enc : Finset ℕ → Word → Word → Hybrid.ChallengeLog → τ → PMF (Word × Hybrid.ChallengeLog × τ))
    (dec : Word → Word → Hybrid.ChallengeLog → τ → PMF (Word × τ)) :
    route p j pk (encodeTuple (List.ofFn (GenericThresholdSig.SecurityTrace.hidden j secrets))) outerBit enc dec =
      route p j pk (encodeTuple (List.ofFn secrets)) outerBit enc dec := by
  funext q s
  unfold route
  dsimp only
  split
  · split
    · split
      · next L he hd valid =>
          split
          · rfl
          · next honest =>
              rw [GenericThresholdSig.SecurityTrace.setup_projection j secrets L valid.1 honest]
      · rfl
    · rfl
  · rfl

/-- The honest-target simulation starts with just the n−1 auxiliary secret keys. -/
theorem masked_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk : Word) (secrets : Fin p.n → Word) (outerBit bit : Bool)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Domain p b S)
    (hc : PKE.Correct b E) (hk : (share p.n pk (j+1),secrets j) ∈ (PKE.keyGen b E).support)
    (A : Machine 3) :
    let masked := GenericThresholdSig.SecurityTrace.hidden j secrets
    A.runWith (handler p b S E k j pk (encodeTuple (List.ofFn masked)) masked outerBit
      (PKE.ccaOracle b E false bit (share p.n pk (j+1)) (secrets j))) (ThresholdDec.paramsWord p) ((.fresh,[]),[]) =
      A.runWith (ideal p b S E k j pk (encodeTuple (List.ofFn secrets)) secrets outerBit bit)
        (ThresholdDec.paramsWord p) ((.fresh,[]),[]) := by
  dsimp only
  rw [run_law _ _ _ _ _ _ _ _ _ _ _ width legal hc hk]
  unfold ideal
  rw [route_hidden]

/-- When the embedded index was corrupted, the two adjacent challenge vector laws coincide. -/
theorem corrupt_reply (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (corrupt : j.val+1 ∈ L) (pk m d : Word) :
    Hybrid.reply p b S E k j.val L pk m d = Hybrid.reply p b S E k (j.val+1) L pk m d := by
  have h (i : ℕ) (x : Word) : Hybrid.component k j.val L i x = Hybrid.component k (j.val+1) L i x := by
    by_cases hi : i=j.val+1
    · subst i; simp [Hybrid.component,corrupt]
    · have eq : i ≤ j.val ↔ i ≤ j.val+1 := by omega
      simp only [Hybrid.component,eq]
  simp only [Hybrid.reply,h]

end Foundations.GenericThresholdDecC.Adaptive
