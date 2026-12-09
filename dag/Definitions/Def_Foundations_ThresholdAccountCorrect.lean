import Definitions.Def_Foundations_ThresholdAccountTrace
import Definitions.Def_Foundations_Impl_GenericThresholdSig_Verifier
import Mathlib.Data.List.GetD

/-! Honest accountability for the independent-key threshold implementation.
The trace bound is computed solely from public parameter and ordinary machine costs. -/
namespace Foundations.ThresholdAccountCorrect
open SigabaNeo Threshold GenericThresholdSig

theorem honest (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (hmess : b.msgLens = p.msgLens)
    (h : Laws p b S I (Signature.cost S)) (hc : Signature.Correct b S) :
    ThresholdSigVariants.traceCorrect (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S)) p I := by
  classical
  intro keys hk m J hm hJ ws hw out hout
  have hg := hk
  rw [h.gen] at hg
  obtain ⟨ks, hks, rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
  obtain ⟨hlen, hall⟩ := iid_support _ _ _ hks
  let atKey := fun j : ℕ => ks.getD (j-1) ([],[])
  have h_at {j : ℕ} (hj : j ∈ J) : atKey j ∈ (Signature.keyGen b S).support := by
    have hz := hJ.1 hj
    simp only [Finset.mem_Icc] at hz
    have hj' : j-1 < ks.length := by omega
    dsimp [atKey]
    rw [List.getD_eq_getElem _ _ hj']
    exact hall _ (List.getElem_mem ..)
  have sel (f : Key → Word) {j : ℕ} (hj : j ∈ J) :
      share p.n (encodeTuple (ks.map f)) j = f (atKey j) := by
    have hz := hJ.1 hj
    simp only [Finset.mem_Icc] at hz
    have hj' : j-1 < ks.length := by omega
    unfold share
    rw [show p.n = (ks.map f).length by simp [hlen], decodeTuple_encodeTuple,
      List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
    simp only [atKey, List.getD_eq_getElem _ _ hj']
  let js := J.sort (· ≤ ·)
  let R := fun j w => ok b S (atKey j).1 m w ∧ List.length w ≤ Signature.cost S
  have hbm : Signature.IsMsg b m := by simpa [Signature.IsMsg, ThresholdSig.IsMsg, hmess] using hm
  have hgood (j : ℕ) (hj : j ∈ js) (w : Word)
      (hw : w ∈ (ThresholdSig.sign p I (share p.n (pack ks).2.2 j) m).support) : R j w := by
    have hj' : j ∈ J := by simpa [js] using hj
    change w ∈ (ThresholdSig.sign p I (share p.n (encodeTuple (ks.map Prod.snd)) j) m).support at hw
    rw [sel Prod.snd hj', h.sign _ (h_at hj') m hm] at hw
    refine ⟨?_, h.width _ (h_at hj') m hm w hw⟩
    intro v hv
    have hv' : v ∈ (Signature.verifyLaw b S (atKey j).1 (atKey j).2 m).support :=
      (PMF.mem_support_bind_iff ..).mpr ⟨w, hw, hv⟩
    rw [(PMF.apply_eq_one_iff ..).mp (hc _ (h_at hj') m hbm)] at hv'
    exact hv'
  unfold ThresholdSig.signAt sharesAt at hw
  rw [List.map_map] at hw
  obtain ⟨hl, hg⟩ := seq_valid _ R js hgood ws hw
  have hlt : ws.length = p.t := by simpa [js, hJ.2] using hl
  have hbnd : ∀ w ∈ ws, w.length ≤ Signature.cost S := by
    intro w hw'
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hw'
    have hz : (js[k]'(by omega), ws[k]) ∈ js.zip ws := by
      have hkz : k < (js.zip ws).length := by simpa [hl] using (show k < js.length by omega)
      rw [← List.getElem_zip (h := hkz)]
      exact List.getElem_mem hkz
    exact (hg _ hz).2
  have clean : bad b S p.n (pack ks).2.1 m J ws = ∅ := by
    classical
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    simp only [bad, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hj
    obtain ⟨⟨u,v⟩, ⟨hu, hno⟩, rfl⟩ := hj
    have hu' : u ∈ J := by simpa [js] using List.of_mem_zip hu |>.1
    have hok := (hg _ hu).1
    change decide (¬ok b S (share p.n (encodeTuple (ks.map Prod.fst)) u) m v) = true at hno
    rw [sel Prod.fst hu'] at hno
    simpa [hok] using hno
  rw [h.combine _ hk m J ws hm hJ hlt hbnd, if_pos clean] at hout
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hout
  refine ⟨signature J ws,ThresholdSig.sigOf_true ..,?_⟩
  have hx := CombineTape.input_len p b S ks m J ws hlen hall hm hJ hlt hbnd
  simp [GGM.length_encodeTuple'] at hx
  apply ThresholdAccountTrace.tape <;> simp [VerifyTape.maxInput,signature,GGM.length_encodeTuple'] <;> omega

end Foundations.ThresholdAccountCorrect
