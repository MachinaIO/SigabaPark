import Definitions.Def_Foundations_ThresholdAccountCost
import Definitions.Def_Foundations_ThresholdSignatureParameters

/-! A complete one-oracle attacker in the ordinary signature forgery experiment
for Game 22.3, including public-input installation, adaptive signing, malformed
submission handling, ordinary verification and the true ordinary signing log. -/
namespace Foundations.ThresholdAccountSecurity
open SigabaNeo Turing Cslib Threshold GenericThresholdSig ThresholdAccountGame
open ThresholdAuxiliaryKeys (Pair)
open ThresholdAccountMachine (Parameters)
open GenericThresholdSig.Adaptive (verifyResult submission)
open ThresholdSignatureParameters (key_width sign_width)

noncomputable def secrets (p : ThresholdSig.Params) (j : Fin p.n) (x : Pair) :=
  encodeTuple (sharesAt p.n (pack (x.1++(([],[]):Key)::x.2)).2.2 ((Finset.Icc 1 p.n).erase (j.val+1)))

noncomputable def config (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 1) (x : Pair) : Parameters where
  p := p
  B := Signature.cost S
  j := j.val+1
  before := encodeTuple (x.1.map Prod.fst)
  afterKey := encodeTuple (x.2.map Prod.fst)
  skip := (MultiTapeTM.frame (Signature.paramsWord b)).length
  keyCap := 2*Signature.cost S+1
  pre := encodeTuple [ThresholdSig.paramsWord p,unary (j.val+1)]
  post := encodeTuple [secrets p j x]
  inputCap := ThresholdSignatureParameters.hostCap b S
  outputCap := 2*(A.time+1)+2*Signature.cost S+2

noncomputable def attacker (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 1) (x : Pair) := (config p b S j A x).machine A (Signature.cost S)

theorem run (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 1) (x : Pair) (key : Key) (hk : key∈(Signature.keyGen b S).support) :
    let O := Signature.signOracle b S none key.2
    (attacker p b S j A x).runWith O (encodeTuple [Signature.paramsWord b,key.1]) [] =
      (A.runWith O (input p (j.val+1) (pack (x.1++(key.1,[])::x.2))) []).map
        (fun r => (submission p (Signature.cost S) (j.val+1) r.1,r.2)) := by
  intro O
  let d := config p b S j A x
  let w := encodeTuple [Signature.paramsWord b,key.1]
  have hp := (key_width b S key hk).1
  have hw : w.length≤d.inputCap := by simp [w,d,config,ThresholdSignatureParameters.hostCap,GGM.length_encodeTuple'];omega
  have eq := ThresholdSessionInit.supported (Signature.paramsWord b) key.1 x.1 x.2 (2*Signature.cost S+1)
    (by simp [MultiTapeTM.length_frame];omega)
  have view : d.visible (d.installed w)=input p (j.val+1) (pack (x.1++(key.1,[])::x.2)) := by
    change ThresholdAccountPorts.view _ _ (ThresholdSetupPacket.fresh _)=_
    rw [show ThresholdSessionInit.embedded d.before d.afterKey d.skip d.keyCap w=_ from eq]
    simp [Parameters.visible,ThresholdAccountPorts.view,d,config,ThresholdSetupPacket.fresh,input,secrets,
      pack,Adaptive.publicView,encodeTuple,List.flatMap_cons,List.append_assoc]
  rw [attacker,Parameters.run _ A _ O (fun q u y hy => sign_width b S key.2 q u y hy) _ hw,view]
  apply Probability.PMF.map_congr_on_support
  intro y hy
  have hout := A.machine.length_output_runOracle_le _ A.time _ y.1 ([] : ThresholdAccountEmbedding.Log) y.2 hy
  have bound := ThresholdSignatureOutput.submission_width p (Signature.cost S) (j.val+1) y.1
  have sz : (submission p (Signature.cost S) (j.val+1) y.1).length≤2*(A.time+1)+2*Signature.cost S+2 := by omega
  simp only [Parameters.finalWord,config,d,List.take_of_length_le sz]

theorem base (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 1) (x : Pair) :
    prob ((Signature.keyGen b S).bind (ThresholdAccountEmbedding.ordinary p b S j A x)) (·=true) ≤
      prob (Signature.forgeExp b S none (attacker p b S j A x)) (Signature.Wins b) := by
  classical
  let draw := fun z : Key => A.runWith (Signature.signOracle b S none z.2)
    (input p (j.val+1) (pack (x.1++(z.1,[])::x.2))) []
  let joint := (Signature.keyGen b S).bind (fun z => (draw z).map (fun r => (z,r)))
  let win := fun u : Key × W × ThresholdAccountEmbedding.Log => ThresholdAccountEmbedding.forged p b S (j.val+1) u.1.1 u.2
  let V := fun u : Key × W × ThresholdAccountEmbedding.Log => verifyResult b S u.1.1
    (submission p (Signature.cost S) (j.val+1) u.2.1) u.2.2
  have lhs : (Signature.keyGen b S).bind (ThresholdAccountEmbedding.ordinary p b S j A x) =
      joint.map (fun u => decide (win u)) := by simp only [joint,PMF.map_bind,PMF.map_comp,Function.comp_def];rfl
  have rhs : Signature.forgeExp b S none (attacker p b S j A x)=joint.bind V := by
    unfold Signature.forgeExp joint;rw [PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    rw [run p b S j A x k hk,PMF.bind_map,PMF.bind_map];rfl
  rw [lhs,rhs]
  have h := HashSign.prob_le_bind joint V (Signature.Wins b) win (by
    intro z _ good
    obtain ⟨m,w,v,hd,hm,hf,he,hv⟩ := good
    intro y hy
    have out : submission p (Signature.cost S) (j.val+1) z.2.1=encodeTuple [m,v] := by
      simp [submission,Adaptive.candidate,hd,he]
    simp only [V,out,verifyResult,show decodeArgs 2 (encodeTuple [m,v])=some [m,v] from CPACipher.decodeArgs_encodeTuple [m,v],
      PMF.mem_support_map_iff] at hy
    obtain ⟨c,hc,rfl⟩ := hy
    exact ⟨hm,hv _ hc,hf⟩)
  simpa only [prob,PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq] using h

theorem nonframing (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (j : Fin p.n) (A : Machine 1) :
    ∃ x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support,
      let R := attacker p b S j A x
      R.cost ≤ (config p b S j A x).work A.cost (Signature.cost S) ∧
      prob (ThresholdSigVariants.frameGame (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S))
        p I (j.val+1) A) (·=true) ≤ prob (Signature.forgeExp b S none R) (Signature.Wins b) := by
  obtain ⟨x,hx,win⟩ := ThresholdAccountEmbedding.reduction p b S I law lens j A
  exact ⟨x,hx,Parameters.cost ..,win.trans (base p b S j A x)⟩

/-- Security-bit transfer only requires a reduction budget for attackers cheaper
than exhaustive search at the claimed threshold security level. -/
theorem accountable (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (correct : Signature.Correct b S) (secure : Signature.Secure b S)
    (budget : ∀ (j : Fin p.n) (A : Machine 1), A.cost < 2^p.secBits →
      ∀ x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support,
        (config p b S j A x).work A.cost (Signature.cost S) * 2^p.secBits ≤ A.cost * 2^b.secBits) :
    ThresholdSigVariants.accountable (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S)) p I := by
  refine ⟨(ThresholdAccountTrace.resources _).1,ThresholdAccountCorrect.honest p b S I lens law correct,?_⟩
  intro v hv A
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hv
  let j : Fin p.n := ⟨v-1,by omega⟩
  have eq : j.val+1=v := by dsimp [j];omega
  rw [←eq]
  unfold WinBits
  by_cases small : A.cost < 2^p.secBits
  · obtain ⟨x,hx,cost,adv⟩ := nonframing p b S I law lens j A
    let R := attacker p b S j A x
    have base := secure R
    unfold WinBits at base
    have room : R.cost * 2^p.secBits ≤ A.cost * 2^b.secBits :=
      (Nat.mul_le_mul_right _ cost).trans (budget j A small x hx)
    have hroom : (R.cost : ℝ)*2^p.secBits ≤ A.cost*2^b.secBits := by exact_mod_cast room
    have pos : (0:ℝ)<2^b.secBits := by positivity
    apply (le_of_mul_le_mul_right · pos)
    calc
      _ ≤ (2:ℝ)^p.secBits*((2:ℝ)^b.secBits*prob (Signature.forgeExp b S none R) (Signature.Wins b)) := by
        rw [←mul_assoc,mul_right_comm];gcongr
      _ ≤ (2:ℝ)^p.secBits*R.cost := by gcongr
      _ ≤ _ := by simpa only [mul_comm (2^p.secBits : ℝ)] using hroom
  · have hc : (2:ℝ)^p.secBits ≤ A.cost := by exact_mod_cast Nat.le_of_not_gt small
    exact (mul_le_of_le_one_right (by positivity) (by unfold prob; exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using PMF.coe_le_one _ true))).trans hc

end Foundations.ThresholdAccountSecurity
