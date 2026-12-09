import Definitions.Def_Foundations_ThresholdCCAParameters

/-! # Exact decision distribution of the compiled, fixed-key adaptive adversary -/
namespace Foundations.ThresholdCCAParameters.Instance
open SigabaNeo Cslib Turing Threshold GenericThresholdDecC
open GenericThresholdSig (Word Key)
open ThresholdCCASession (Session)
variable (i : ThresholdCCAParameters.Instance)
private def outcome (q : Word) (s : Adaptive.Phase) :=
  decide (q=[true]) && match s with | .active _ => true | _ => false

private theorem decision (q : Word) (s : Session) :
    decide (ThresholdDecisionPort.answer q (ThresholdCCASession.encode s)=[true])=outcome q s.2.1 := by
  obtain ⟨pk,phase,log⟩ := s
  cases phase <;> simp [ThresholdDecisionPort.answer,ThresholdCCASession.encode,ThresholdSetupPacket.fresh,
    ThresholdCCAIngress.live,outcome]

theorem supported_run (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp i.p) i.S (ThresholdDec.IsMsg i.p) i.k)
    (legal : Adaptive.Domain i.p i.b i.S) (correct : PKE.Correct i.b i.E) (bit : Bool) (z : Key)
    (hz : z∈(PKE.keyGen i.b i.E).support) :
    let O := PKE.ccaOracle i.b i.E false bit z.1 z.2
    ((i.data.machine i.A i.hostCap).runWith O (PKE.view i.b z.1) []).map (fun r => decide (r.1=[true])) =
      ThresholdAuxiliaryKeys.decryption i.p i.b i.S i.E i.k i.j i.outer i.A i.x z.1 O [] := by
  intro O
  let pk := GenericThresholdSig.Adaptive.publicView i.x.1 i.x.2 z.1
  have pre := i.lengths.1
  have post := i.lengths.2
  have pv : share i.p.n pk (i.j.val+1)=z.1 := by
    let ks := i.x.1++z::i.x.2
    have len : (ks.map Prod.fst).length=i.p.n := by simp [ks,pre,post];omega
    have e : pk=encodeTuple (ks.map Prod.fst) := by simp [ks,pk,GenericThresholdSig.Adaptive.publicView]
    unfold share
    rw [e,show decodeTuple i.p.n (encodeTuple (ks.map Prod.fst)) = _ from len ▸ decodeTuple_encodeTuple (ks.map Prod.fst)]
    simp [ks,List.getD_eq_getElem?_getD,List.getElem?_append_right,pre]
  have sk : i.raw z i.j=z.2 := by
    simp [raw,List.getD_eq_getElem?_getD,List.getElem?_append_right,pre]
  have mask : GenericThresholdSig.SecurityTrace.hidden i.j (i.raw z) =
        GenericThresholdSig.SecurityTrace.hidden i.j i.data.secret := by
    funext h;by_cases e : h=i.j
    · simp [GenericThresholdSig.SecurityTrace.hidden,e]
    · simpa only [GenericThresholdSig.SecurityTrace.hidden,e,ite_false,data,core] using i.raw_other z h e
  have hk : (share i.p.n pk (i.j.val+1),i.raw z i.j)∈(PKE.keyGen i.b i.E).support := by rwa [pv,sk]
  have tr := ThresholdCCASession.transcript i.p i.b i.S i.E i.k i.j pk i.data.ids (i.raw z) i.outer bit i.A width legal correct hk
  dsimp only at tr
  rw [pv,sk,mask] at tr
  have obs := congrArg (PMF.map (fun r : Word × Adaptive.Private × List Word => outcome r.1 r.2.1.1)) tr
  simp only [PMF.map_comp,Function.comp_def,ThresholdCCASession.strip,ThresholdCCAHistoryProjection.project] at obs
  have view : i.data.pk (PKE.view i.b z.1)=pk := ThresholdCCASessionInit.supported ..
  have cap : (PKE.view i.b z.1).length ≤ i.hostCap := by
    have kw := (GenericThresholdDec.Bounds.keys_le _ _ hz).1
    simp [PKE.view,hostCap,GGM.length_encodeTuple'];omega
  rw [i.data.run O i.A i.hostCap i.fits width (i.encryption_width bit z)
    (ThresholdCCAOpenWidth.ordinary _ _ _ _ _) le_rfl _ cap,PMF.map_comp]
  simp only [Function.comp_def,decision,ThresholdCCAPorts.Data.initial,view]
  exact obs.symm

end Foundations.ThresholdCCAParameters.Instance
