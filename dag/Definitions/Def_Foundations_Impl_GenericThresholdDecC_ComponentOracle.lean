import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Hybrid

/-! # Base CCA queries for one embedded threshold server -/
namespace Foundations.GenericThresholdDecC.Hybrid
open SigabaNeo
open GenericThresholdSig (Word)

abbrev ChallengeLog := List (Word × Word)

/-- Each saved target ciphertext encrypts a legal framed message with its recorded AD. -/
def Witnessed (b : PKE.Params) (E : Impl PKE.sig) (pk : Word) (log : ChallengeLog) :=
  ∀ c d, (c,d) ∈ log → ∃ x, PKE.IsMsg b (encodeTuple [d,x]) ∧
    c ∈ (PKE.enc b E pk (encodeTuple [d,x])).support

/-- Replayed components of earlier vector challenges are rejected locally.
Fresh components are sent to the ordinary CCA decryption oracle. -/
theorem decrypt_component (b : PKE.Params) (E : Impl PKE.sig) (hc : PKE.Correct b E)
    (pk sk : Word) (hk : (pk,sk) ∈ (PKE.keyGen b E).support)
    (log : ChallengeLog) (hw : Witnessed b E pk log) (bit : Bool) (c d : Word)
    (hd : d ∉ log.map Prod.snd) :
    (if c ∈ log.map Prod.fst then PMF.pure [] else
      (PKE.ccaOracle b E false bit pk sk (PKE.decOp,c) (log.map Prod.fst)).map
        (fun r => GenericThresholdDec.untag d r.1)) =
      (PKE.dec b E sk c).map (untag b d) := by
  by_cases h : c ∈ log.map Prod.fst
  · rw [if_pos h]
    obtain ⟨⟨_,d'⟩,hl,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hm,hx⟩ := hw _ _ hl
    have ne : d' ≠ d := by
      intro he
      subst d
      exact hd (List.mem_map.mpr ⟨_,hl,rfl⟩)
    apply Eq.symm
    apply Glue.map_eq_pure_of_support
    intro raw hr
    have z := (PMF.mem_support_bind_iff ..).mpr ⟨_,hx,hr⟩
    rw [ElGamal.eq_pure_of_apply_eq_one (hc pk sk _ hk hm),PMF.mem_support_pure_iff] at z
    exact z ▸ wrong_ad b d' d x ne
  · simp only [if_neg h,PKE.ccaOracle,show PKE.decOp ≠ PKE.encOp by decide,ite_false,h,PMF.map_comp]
    rfl

theorem encrypt_component (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (m d w pk : Word) (hm : ThresholdDec.IsMsg p m)
    (hw : w ∈ (SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S m).support)
    (i : Fin p.n) (legal : PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)]))
    (bit : Bool) :
    let x := Threshold.share p.n w (i+1)
    PKE.encAnswer b E bit pk (encodeTuple [encodeTuple [d,x],encodeTuple [d,fill k]]) =
      some (PKE.enc b E pk (if bit then encodeTuple [d,fill k] else encodeTuple [d,x])) := by
  dsimp only
  have eqLen := query_lengths p S k width m d hm w hw i
  have hfill : PKE.IsMsg b (encodeTuple [d,fill k]) := by
    unfold PKE.IsMsg HasLen at legal ⊢
    rwa [← eqLen]
  rw [GenericThresholdDec.SecurityInterface.component_query _ _ _ _ _ _ _ legal hfill,
    if_pos ((GenericThresholdDec.SecurityInterface.component_lengths ..).mp eqLen)]

/-- Sample a full vector with one challenge port at the boundary between
two adjacent games. A corrupt boundary index uses local encryption in both games. -/
noncomputable def challengeBatch (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (k r : ℕ) (L : Finset ℕ) (pk d w : Word) (challenge : Word → Word → PMF Word) :=
  Threshold.seqPMF (List.ofFn fun i : Fin p.n =>
    let j := i.val+1
    let x := Threshold.share p.n w j
    if j=r+1 ∧ j ∉ L then challenge (encodeTuple [d,x]) (encodeTuple [d,fill k])
    else PKE.enc b E (Threshold.share p.n pk j) (encodeTuple [d,component k r L j x]))

theorem adjacent_batch (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (k r : ℕ) (L : Finset ℕ) (pk d w : Word) (bit : Bool) :
    challengeBatch p b E k r L pk d w (fun u v =>
      PKE.enc b E (Threshold.share p.n pk (r+1)) (if bit then v else u)) =
    batch p b E pk d (fun j => component k (if bit then r+1 else r) L j (Threshold.share p.n w j)) := by
  unfold challengeBatch batch
  apply congrArg Threshold.seqPMF
  apply congrArg List.ofFn
  funext i
  dsimp only
  by_cases hit : i.val+1=r+1 ∧ i.val+1 ∉ L
  · have lo : ¬ i.val+1 ≤ r := by omega
    have hi : i.val+1 ≤ r+1 := hit.1.le
    rw [if_pos hit]
    cases bit <;> simp only [Bool.false_eq_true,ite_false,ite_true,component,lo,hi,hit.2,not_false_eq_true,
      and_self,false_and,true_and] <;> rw [hit.1]
  · have eqv : (i.val+1 ≤ r+1 ∧ i.val+1 ∉ L) ↔ (i.val+1 ≤ r ∧ i.val+1 ∉ L) := by
      constructor
      · rintro ⟨hi,hL⟩
        exact ⟨by by_contra h;exact hit ⟨by omega,hL⟩,hL⟩
      · rintro ⟨hi,hL⟩
        exact ⟨by omega,hL⟩
    rw [if_neg hit]
    cases bit <;> simp only [Bool.false_eq_true,ite_false,ite_true,component,eqv]

end Foundations.GenericThresholdDecC.Hybrid
