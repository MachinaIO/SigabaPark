import Definitions.Def_Foundations_Impl_GenericThresholdDec

/-! # Assemble the threshold decryption laws from their packed-key versions -/
namespace Foundations.GenericThresholdDec
open SigabaNeo
open GenericThresholdSig (Word Key iid_support)

def CombineSpec (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (I : Impl ThresholdDec.sig)
    (K : List Bool × List Bool × List Bool) : Prop :=
  ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
  ∀ c ∈ (ThresholdDec.enc p I K.1 m d).support, ∀ J, Threshold.IsIndexSet p.n p.t J →
  ∀ xs : List (List Bool), xs.length = p.t →
  (xs.map (true :: ·)) ∈ (ThresholdDec.decAt p I K.2.2 c d J).support →
    ThresholdDec.combine p I K.2.1 c d J (xs.map (true :: ·)) =
      (SecretSharing.combine (Z:=words) (sp p) S J xs).map (true :: ·)

private theorem keys_forall {α : Type} (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (P : α → Prop) (f : List Key → α) (μ : PMF α) (hμ : μ = (GenericThresholdSig.iid (PKE.keyGen b E) p.n).map f)
    (h : ∀ ks, ks.length=p.n → (∀ k ∈ ks, k ∈ (PKE.keyGen b E).support) → P (f ks)) :
    ∀ K ∈ μ.support, P K := by
  intro K hK
  rw [hμ,PMF.mem_support_map_iff] at hK
  obtain ⟨ks,hks,rfl⟩ := hK
  have ⟨hn,hk⟩ := iid_support _ _ _ hks
  exact h ks hn hk

theorem assemble (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (I : Impl ThresholdDec.sig)
    (gen : ThresholdDec.keyGen p I = (GenericThresholdSig.iid (PKE.keyGen b E) p.n).map pack)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support, ∀ i : Fin p.n, PKE.IsMsg b (encodeTuple [d,Threshold.share p.n w (i+1)]))
    (enc : ∀ ks : List Key, ∀ m d, ks.length=p.n → (∀ k ∈ ks, k ∈ (PKE.keyGen b E).support) →
      ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d → ThresholdDec.enc p I (pack ks).1 m d =
        (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w => (components p b E (pack ks).1 d w).map encodeTuple))
    (dec : ∀ (ks : List Key) (d w : Word) (cs : List Word), ks.length=p.n → (∀ k ∈ ks, k ∈ (PKE.keyGen b E).support) →
      ThresholdDec.IsAD p d → cs ∈ (components p b E (pack ks).1 d w).support → ∀ i : Fin ks.length,
      ThresholdDec.dec p I (serverKey i ks[i].2) (encodeTuple cs) d = (PKE.dec b E ks[i].2 (cs.getD i [])).map (untag d))
    (comb : ∀ (ks : List Key), ks.length=p.n → (∀ k ∈ ks, k ∈ (PKE.keyGen b E).support) →
      ∀ m d : Word, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d → ∀ c : Word,
      c ∈ (ThresholdDec.enc p I (pack ks).1 m d).support → ∀ J, Threshold.IsIndexSet p.n p.t J →
      ∀ xs : List Word, xs.length=p.t → (xs.map (true :: ·)) ∈ (ThresholdDec.decAt p I (pack ks).2.2 c d J).support →
      ThresholdDec.combine p I (pack ks).2.1 c d J (xs.map (true :: ·)) =
        (SecretSharing.combine (Z:=words) (sp p) S J xs).map (true :: ·)) :
    Laws p b S E I := by
  refine ⟨gen,domain,?_,?_,?_⟩
  · intro K hK m d hm hd
    rw [gen,PMF.mem_support_map_iff] at hK
    obtain ⟨ks,hks,rfl⟩ := hK
    have ⟨hn,hk⟩ := iid_support _ _ _ hks
    exact enc ks m d hn hk hm hd
  · intro ks hn hk m d _ hd w _ cs hc i
    exact dec ks d w cs hn hk hd hc i
  · exact keys_forall p b E (CombineSpec p S I) pack _ gen comb

end Foundations.GenericThresholdDec
