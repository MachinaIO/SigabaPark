import Definitions.Def_Foundations_ThresholdSignatureSubmission
import Definitions.Def_Foundations_Impl_GenericThresholdSig_SecurityBound
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Transfer

/-! # Transferring compiled, fixed-auxiliary-key transcripts to the ordinary games -/
namespace Foundations.ThresholdAuxiliaryKeys
open SigabaNeo Cslib GenericThresholdSig GenericThresholdDecC

theorem signature_machine (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (A : Machine 2) (j : Fin p.n) (lens : b.msgLens=p.msgLens) (budget : ℕ)
    (compile : ∀ x ∈ (sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support,
      ∃ R : Machine 1, R.cost ≤ budget ∧ ∀ z ∈ (Signature.keyGen b S).support,
      R.runWith (Signature.signOracle b S none z.2) (encodeTuple [Signature.paramsWord b,z.1]) [] =
      (GenericThresholdSig.Adaptive.execute p b S j A x z.1 (Signature.signOracle b S none z.2) []).map
        (fun r => (GenericThresholdSig.Adaptive.submission p (Signature.cost S) (j.val+1) r.1,r.2.2))) :
    ∃ R : Machine 1, SecurityTrace.Simulates p b S (GenericThresholdSig.implementation p b S)
      (Signature.cost S) A (j.val+1) R ∧ R.cost ≤ budget := by
  obtain ⟨x,hx,gap⟩ := fixed_signature p b S _ _ (GenericThresholdSig.implementation_laws p b S lens) lens A j
  obtain ⟨R,cost,run⟩ := compile x hx
  obtain ⟨l,r⟩ := (valid _ _ _ _).mp hx
  exact ⟨R,gap.trans (GenericThresholdSig.Adaptive.base_bound p b S _ j A x (iid_support _ _ _ l).1
    (iid_support _ _ _ r).1 lens R run),cost⟩

theorem decryption_machine (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer : Bool) (A : Machine 3)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (legal : GenericThresholdDecC.Adaptive.Domain p b S) (correct : PKE.Correct b E) (budget : ℕ)
    (compile : ∀ x ∈ (sample (PKE.keyGen b E) j.val (p.n-j.val-1)).support,
      ∃ R : Machine 2, R.cost ≤ budget ∧ ∀ bit z, z ∈ (PKE.keyGen b E).support →
        (R.runWith (PKE.ccaOracle b E false bit z.1 z.2) (PKE.view b z.1) []).map
          (fun r => decide (r.1=[true])) =
        decryption p b S E k j outer A x z.1 (PKE.ccaOracle b E false bit z.1 z.2) []) :
    ∃ R : Machine 2, Hybrid.Simulates p b S E k A outer j R ∧ R.cost ≤ budget := by
  obtain ⟨x,hx,gap⟩ := fixed_decryption p b S E k j outer A width legal correct
  obtain ⟨R,cost,run⟩ := compile x hx
  have eqn (bit : Bool) : (PKE.ccaExp b E false bit R).map (fun r => decide (r.1=[true])) =
      decGame p b S E k j outer A x bit := by
    unfold PKE.ccaExp decGame
    rw [PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ (run bit)
  refine ⟨R,?_,cost⟩
  rw [← eqn false,← eqn true] at gap
  simpa only [Hybrid.Simulates,outputsOne,prob,PMF.toOuterMeasure_map_apply,Set.preimage,
    Set.mem_setOf_eq,decide_eq_true_eq] using gap

end Foundations.ThresholdAuxiliaryKeys
