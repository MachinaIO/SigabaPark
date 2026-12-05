import Definitions.Def_Foundations_OkamotoAdaptiveNonce
import Definitions.Def_Foundations_SigmaSemanticSessions
import Definitions.Def_Foundations_OkamotoProbeGame

/-! Exact witness hiding with ideal nonces and a clock-dependent statistical
witness-hiding bound for the implemented concurrent Okamoto prover. -/
namespace Foundations.OkamotoAdaptiveWitness
open SigabaNeo Cslib Cslib.Probability DLog Okamoto LinearSigma OkamotoAdaptiveNonce
open scoped ENNReal
variable (P : ZpParams) (hv : P.Valid) (h : F P) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)

noncomputable def protocol : SigmaSemanticSessions.Protocol (F P × F P) (F P) := by
  letI := Schnorr.fact_q hv
  exact ⟨fun _ y => (idealPair P.q).map fun r => ((model P hv h).vword ((model P hv h).linear y r),(model P hv h).xword r),
    fun x y s c => SigmaProtocol.respond (R:=rel P hv h) p I x y s c⟩

theorem ideal_oracle (x : F P × F P) (y : F P) :
    ideal P hv h p I x y=SigmaSemanticSessions.oracle p (protocol P hv h p I) x y := by
  letI := Schnorr.fact_q hv
  funext q ss
  by_cases ho : q.1=0
  · simp [ideal,SigmaSemanticSessions.oracle,protocol,ho,PMF.map_comp,Function.comp_def]
  · simp only [ideal,SigmaSemanticSessions.oracle,SigmaProtocol.wiOracle,ho,ite_false,protocol]
    generalize decodeArgs 2 q.2 = arg
    rcases arg with _ | ⟨_ | ⟨i,_ | ⟨c,_ | ⟨a,as⟩⟩⟩⟩ <;> rfl

theorem ideal_view (t : ℕ) (laws : ProtocolLaws P hv h p t I) (x : F P × F P) (y : F P)
    (hx : (rel P hv h).rel x y) (c : List Bool) (hc : SigmaProtocol.IsChal p c) :
    letI := Schnorr.fact_q hv
    let M := model P hv h
    let k := challenge P.q c
    SigmaSemanticSessions.view (protocol P hv h p I) x y c =
      (idealPair P.q).map fun z => (M.vword (M.linear y z-k • M.target y),M.xword z) := by
  letI := Schnorr.fact_q hv
  intro M k
  let μ := idealPair P.q
  let f := fun z => (M.vword (M.linear y z-k • M.target y),M.xword z)
  have perm : μ.map (fun z => z+k • x)=μ := by
    change ((idealPair P.q).map _)=idealPair P.q
    rw [show idealPair P.q=Probability.PMF.uniformOfFintype (F P × F P) from Probability.PMF.uniformOfFintype_prod _ _]
    exact Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight (k • x))
  have eq : μ.map (fun z => (M.vword (M.linear y z),M.xword (z+k • x)))=μ.map f := by
    have e := congrArg (PMF.map f) perm
    simpa only [PMF.map_comp,Function.comp_def,f,map_add,map_smul,show M.linear y x=M.target y from hx,add_sub_cancel_right] using e
  apply Eq.trans _ eq
  unfold SigmaSemanticSessions.view
  change ((μ.map _).bind _) = _
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z _
  change ((SigmaProtocol.respond (R:=rel P hv h) p I x y (M.xword z) c).map _)=_
  rw [laws.respond _ _ _ _ hc,PMF.pure_map]
  rfl

theorem independent (t : ℕ) (laws : ProtocolLaws P hv h p t I) (A : Machine 2) (input : List Bool)
    (x x' : F P × F P) (y : F P) (hx : (rel P hv h).rel x y) (hx' : (rel P hv h).rel x' y) :
    ((A.runWith (ideal P hv h p I x y) input []).map Prod.fst)=
    ((A.runWith (ideal P hv h p I x' y) input []).map Prod.fst) := by
  rw [ideal_oracle,ideal_oracle]
  exact SigmaSemanticSessions.run_eq p (protocol P hv h p I) x y x' (fun c hc =>
    (ideal_view P hv h p I t laws x y hx c hc).trans (ideal_view P hv h p I t laws x' y hx' c hc).symm)
    (A.machine.runOracle A.time input) [] (by simp)

theorem approximate (t : ℕ) (laws : ProtocolLaws P hv h p t I) (A : Machine 2)
    (x x' : F P × F P) (y : F P) (hx : (rel P hv h).rel x y) (hx' : (rel P hv h).rel x' y) :
    let δ := A.time*(error P.q t+error P.q t)
    CloseTo (SigmaProtocol.wiOutput (rel P hv h) p I A x y)
      (SigmaProtocol.wiOutput (rel P hv h) p I A x' y) (δ+δ) := by
  let input := encodeTuple [SigmaProtocol.paramsWord (rel P hv h) p,(rel P hv h).encY y]
  have l := (OkamotoAdaptiveNonce.run P hv h p I x y t laws A input []).map Prod.fst
  have r := (OkamotoAdaptiveNonce.run P hv h p I x' y t laws A input []).map Prod.fst
  rw [independent P hv h p I t laws A input x x' y hx hx'] at l
  exact l.trans r.symm

end Foundations.OkamotoAdaptiveWitness
