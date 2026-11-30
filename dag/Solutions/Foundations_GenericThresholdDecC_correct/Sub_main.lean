import Definitions.Def_Foundations_Impl_GenericThresholdDecC_GuardedLaws
import Definitions.Def_Foundations_Impl_GenericThresholdDec_MessageDomain

open SigabaNeo Foundations Threshold GenericThresholdDec
open GenericThresholdSig (Word iid_support)

private theorem on_domain (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (I : Impl ThresholdDec.sig) (h : Laws p b S E I)
    (hpke : PKE.Correct b E) (hss : SharingCorrectOnMessages p S) :
    ThresholdDec.Correct p I := by
  classical
  intro keys hk m d J hm hd hJ c hc shares hs out ho
  have hg := hk
  rw [h.gen] at hg
  obtain ⟨ks, hks, rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
  obtain ⟨hl, hall⟩ := iid_support _ _ _ hks
  have he := hc
  rw [h.enc _ hk m d hm hd] at he
  obtain ⟨w, hw, hc'⟩ := (PMF.mem_support_bind_iff ..).mp he
  obtain ⟨cs, hcs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hc'
  let js := J.sort (· ≤ ·)
  let xs := js.map (fun j => share p.n w j)
  obtain ⟨ys, hrestrict, hrecon⟩ := hss m hm w hw J hJ
  have extend : ys = xs := by
    unfold SecretSharing.restrict at hrestrict
    unfold decodeArgs at hrestrict
    split at hrestrict
    · unfold xs js share decodeTuple
      simp only [sp] at *
      split
      · simpa using (Option.some.inj hrestrict).symm
      · contradiction
    · simp at hrestrict
  subst ys
  have one (j : ℕ) (hj : j ∈ js) :
      ThresholdDec.dec p I (share p.n (pack ks).2.2 j) (encodeTuple cs) d =
        PMF.pure (true :: share p.n w j) := by
    have hz := hJ.1 (show j ∈ J by simpa [js] using hj)
    simp only [Finset.mem_Icc] at hz
    let i : Fin ks.length := ⟨j-1, by omega⟩
    let idx : Fin p.n := ⟨j-1, by omega⟩
    have hj' : i.val + 1 = j := by dsimp [i]; omega
    have hidx : idx.val + 1 = j := hj'
    have key (f : Fin ks.length → Word) :
        share p.n (encodeTuple (List.ofFn f)) j = f i := by
      unfold share
      rw [show p.n = (List.ofFn f).length by simp [hl], decodeTuple_encodeTuple,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hpub : share p.n (pack ks).1 j = ks[i].1 := by
      change share p.n (encodeTuple (ks.map Prod.fst)) j = _
      rw [show ks.map Prod.fst = List.ofFn (fun i : Fin ks.length => ks[i].1) by
        ext t v u <;> simp, key]
    change ThresholdDec.dec p I (share p.n (encodeTuple (List.ofFn _)) j) _ _ = _
    rw [key, h.dec ks hl hall m d hm hd w hw cs hcs i]
    let μs := List.ofFn fun a : Fin p.n =>
      PKE.enc b E (share p.n (pack ks).1 (a+1)) (encodeTuple [d,share p.n w (a+1)])
    have info := (seq_get μs cs hcs).2 ⟨idx, by simp [μs]⟩
    simp only [μs, Fin.getElem_fin, List.getElem_ofFn, hidx, hpub] at info
    have hh := hpke ks[i].1 ks[i].2 _ (hall ks[i] (List.getElem_mem i.isLt)) (h.domain m d hm hd w hw idx)
    rw [hidx] at hh
    simp only [Fin.getElem_fin] at hh
    have supp : ∀ v ∈ (PKE.dec b E ks[i].2 (cs.getD i [])).support,
        v = true :: encodeTuple [d,share p.n w j] := by
      intro v hv
      have helem := (PMF.mem_support_bind_iff ..).mpr ⟨_, info, hv⟩
      simp only [Fin.getElem_fin] at helem
      rw [(PMF.apply_eq_one_iff ..).mp hh] at helem
      exact helem
    have un : untag d (true :: encodeTuple [d,share p.n w j]) = true :: share p.n w j := by
      simp only [untag]
      rw [show decodeArgs 2 (encodeTuple [d,share p.n w j]) = some [d,share p.n w j] from
        CPACipher.decodeArgs_encodeTuple [d,share p.n w j]]
      simp
    apply PMF.ext
    intro a
    have uniq : ((PKE.dec b E ks[i].2 (cs.getD i [])).map (untag d)).support =
        {true :: share p.n w j} := by
      rw [PMF.support_map]
      apply Set.eq_singleton_iff_unique_mem.mpr
      obtain ⟨v,hv⟩ := (PKE.dec b E ks[i].2 (cs.getD i [])).support_nonempty
      exact ⟨⟨v,hv,(supp v hv) ▸ un⟩,fun z ⟨v,hv,he⟩ => he ▸ (supp v hv) ▸ un⟩
    by_cases ha : a = true :: share p.n w j
    · subst a; rw [(PMF.apply_eq_one_iff ..).mpr uniq, PMF.pure_apply_self]
    · rw [(PMF.apply_eq_zero_iff ..).mpr (by rw [uniq]; exact ha), PMF.pure_apply_of_ne _ _ ha]
  have decEq : ThresholdDec.decAt p I (pack ks).2.2 (encodeTuple cs) d J =
      PMF.pure (xs.map (true :: ·)) := by
    rw [← GenericThresholdDec.seq_pure]
    unfold ThresholdDec.decAt sharesAt
    simp only [List.map_map, xs]
    congr 1
    apply List.map_congr_left
    exact one
  have r : shares = xs.map (true :: ·) := by simpa [decEq] using hs
  subst shares
  have xlen : xs.length = p.t := by simpa [xs,js] using hJ.2
  rw [h.combine _ hk m d hm hd _ hc J hJ xs xlen hs] at ho
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
  rw [(PMF.apply_eq_one_iff ..).mp hrecon] at hz
  have hm' : z = m := hz
  exact hm' ▸ ThresholdDec.resultOf_true p J m hm

theorem solution (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (hpke₀ : PKE.Correct b E) (hss : SharingCorrectOnMessages p S)
    (domain : ∀ m d, ThresholdDec.IsMsg p m → ThresholdDec.IsAD p d →
      ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support, ∀ i : Fin p.n,
        PKE.IsMsg b (encodeTuple [d,share p.n w (i+1)])) :
    ThresholdDec.Correct p (GenericThresholdDecC.implementation p b S E) := by
  let E' := GenericThresholdDecC.base b E
  let I := GenericThresholdDecC.implementation p b S E
  have hpke := GenericThresholdDecC.base_correct b E hpke₀
  have h : Laws p b S E' I := GenericThresholdDecC.guarded_laws p b S E' domain
  exact on_domain p b S E' I h hpke hss
