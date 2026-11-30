import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Guarded

/-! # Honest execution and arbitrary-query laws of corrected threshold decryption -/
namespace Foundations.GenericThresholdDecC
open SigabaNeo Threshold
open GenericThresholdSig (Word Key)
open GenericThresholdDec (pack serverKey sp words)
set_option maxRecDepth 8192

theorem decoded_vector (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support)
    (i : Fin ks.length) (d : Word) (hd : ThresholdDec.IsAD p d) (cs : List Word)
    (hl : cs.length=p.n) (hw : ∀ x ∈ cs, x.length ≤ PKE.cost E) :
    ThresholdDec.dec p (guarded p b S E) (serverKey i ks[i].2) (encodeTuple cs) d =
      (PKE.dec b E ks[i].2 (cs.getD i [])).map (GenericThresholdDec.untag d) := by
  rw [arbitrary_ciphertext _ _ _ _ _ hn hk _ _ _ hd, if_pos ((VectorGuard.accepts ..).2 ⟨_,hl,hw,rfl⟩)]
  rw [← hl,GenericThresholdSig.ShareTape.parts_valid _ _ hw]

theorem gen_eq (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :
    ThresholdDec.keyGen p (guarded p b S E) = ThresholdDec.keyGen p (GenericThresholdDec.implementation p b S E) := by
  simp only [ThresholdDec.keyGen,out3,Impl.run,guarded,show ThresholdDec.Alg.keyGen ≠ ThresholdDec.Alg.dec by decide,ite_false]

theorem enc_eq (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :
    ThresholdDec.enc p (guarded p b S E) = ThresholdDec.enc p (GenericThresholdDec.implementation p b S E) := by
  funext pk m d
  simp only [ThresholdDec.enc,out1,Impl.run,guarded,show ThresholdDec.Alg.enc ≠ ThresholdDec.Alg.dec by decide,ite_false]

theorem combine_eq (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :
    ThresholdDec.combine p (guarded p b S E) = ThresholdDec.combine p (GenericThresholdDec.implementation p b S E) := by
  funext pk c d J xs
  simp only [ThresholdDec.combine,out1,Impl.run,guarded,show ThresholdDec.Alg.combine ≠ ThresholdDec.Alg.dec by decide,ite_false]

theorem guarded_laws (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support, ∀ i : Fin p.n, PKE.IsMsg b (encodeTuple [d,share p.n w (i+1)])) :
    GenericThresholdDec.Laws p b S E (guarded p b S E) := by
  refine GenericThresholdDec.assemble p b S E (guarded p b S E) ?_ domain ?_ ?_ ?_
  · rw [gen_eq]
    exact GenericThresholdDec.setup_law p b S E
  · intro ks m d hn hk hm hd
    rw [enc_eq]
    exact GenericThresholdDec.encryption_law p b S E ks m d hn hk hm hd
  · intro ks d w cs hn hk hd hc i
    obtain ⟨hl,hw⟩ := GenericThresholdDec.Bounds.component_bounds p b E (pack ks).1 d w hc
    exact decoded_vector _ _ _ _ _ hn hk _ _ hd _ hl hw
  · intro ks hn hk m d hm hd c hc J hj xs hl hx
    rw [combine_eq]
    rw [enc_eq] at hc
    refine GenericThresholdDec.combine_law p b S E ks hn hk m d hm hd c hc J hj xs hl ?_
    rw [GenericThresholdDec.encryption_law _ _ _ _ _ _ _ hn hk hm hd,PMF.mem_support_bind_iff] at hc
    obtain ⟨w,_,hcs⟩ := hc
    obtain ⟨cs,hparts,rfl⟩ := (PMF.mem_support_map_iff ..).mp hcs
    obtain ⟨hlen,hwidth⟩ := GenericThresholdDec.Bounds.component_bounds p b E (pack ks).1 d w hparts
    suffices h : ThresholdDec.decAt p (guarded p b S E) (pack ks).2.2 (encodeTuple cs) d J =
        ThresholdDec.decAt p (GenericThresholdDec.implementation p b S E) (pack ks).2.2 (encodeTuple cs) d J by rwa [← h]
    unfold ThresholdDec.decAt sharesAt
    apply congrArg seqPMF
    simp only [List.map_map]
    apply List.map_congr_left
    intro j hj'
    have hz := hj.1 (show j ∈ J by simpa using hj')
    simp only [Finset.mem_Icc] at hz
    let i : Fin ks.length := ⟨j-1,by omega⟩
    have key (f : Fin ks.length → Word) : share p.n (encodeTuple (List.ofFn f)) j = f i := by
      unfold share
      rw [show p.n = (List.ofFn f).length by simp [hn],decodeTuple_encodeTuple,
        List.getD_eq_getElem _ _ (by simp;omega),List.getElem_ofFn]
    simp only [Function.comp_apply]
    rw [show share p.n (pack ks).2.2 j = serverKey i ks[i].2 from key _,decoded_vector _ _ _ _ _ hn hk _ _ hd _ hlen hwidth,
      GenericThresholdDec.decryption_law _ _ _ _ _ _ w _ hn hk hd hparts _]

noncomputable def implementation (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :=
  guarded p b S (base b E)
end Foundations.GenericThresholdDecC
