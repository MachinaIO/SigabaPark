import Definitions.Def_Foundations_OkamotoSingleActive

/-! Sample the external-base Okamoto representation on tape and use the
native collision solver after the same five-channel source machine is forked. -/
namespace Foundations.OkamotoSingleSampled
open SigabaNeo Cslib Probability OkamotoActive DLog OkamotoCollisionTape OkamotoSingleActive
open SigmaNativeFinalResume SigmaNativeProbeCapture SigmaMachineRewind
open scoped ENNReal Cslib.Probability.PMF
variable (P : ZpParams) [Fact P.q.Prime] (v : P.Valid)
variable {C S : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ ZMod P.q)
variable (A : Attack C (ZMod P.q) S P.q) (probe : Probe P S)
noncomputable def body (h : ZMod P.q) (k : ZMod P.q × ZMod P.q) :=
  (recovered ι (1:ZMod P.q) A (start 1 probe h k.1 k.2)).bind fun o =>
    (OkamotoProbeGame.after P v k.1 k.2 o).map fun raw => decide (raw=encodeTuple [sc P h])
noncomputable def arithmetic :=
  let U := Probability.PMF.uniformOfFintype (ZMod P.q)
  U.bind fun h => U.bind fun b => U.bind fun a => body P v ι A probe h (a,b)
theorem dominates : OkamotoActive.game ι (1:ZMod P.q) A probe true ≤ arithmetic P v ι A probe true := by
  classical
  unfold OkamotoActive.game OkamotoActive.bases OkamotoActive.inverter arithmetic body
  simp only [PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_apply]
  apply mono_bind
  intro h _
  simp only [smul_eq_mul,mul_one]
  apply mono_bind;intro b _
  apply mono_bind;intro a _
  rw [←PMF.bind_pure_comp]
  apply mono_bind;intro o _
  cases o with
  | none => simp [getLog,OkamotoProbeGame.after]
  | some pair =>
    rcases pair with ⟨k,c,d⟩
    by_cases ne : b=d
    · simp [getLog,ne]
    · by_cases valid : c • (1:ZMod P.q)+d • h=(pub 1 h a b).2
      · rw [OkamotoProbeGame.after,solve_run P v a b c d ne,PMF.pure_map]
        have out : (a-c)/(d-b)=h := SigmaSelection.okamoto_collision (y:=a+b*h) rfl
          (by simpa [pub,smul_eq_mul] using valid) ne
        simp [getLog,ne,valid,out] <;> split <;> simp
      · have bad : ¬(c+d*h=(pub 1 h a b).2) := by simpa [smul_eq_mul] using valid
        simp [getLog,bad]


noncomputable def sampledGame (t : ℕ) :=
  (Probability.PMF.uniformOfFintype (ZMod P.q)).bind fun h =>
    ((OkamotoClosedKey.keygen P t).run (P.elt h.val)).bind fun w =>
      body P v ι A probe h (Function.invFun (OkamotoSampledFork.packet P v h) w)
open OkamotoAdaptiveFork (loss event)
theorem close (t : ℕ) : CloseTo (sampledGame P v ι A probe t) (arithmetic P v ι A probe)
    (ENNReal.ofReal (loss t 1 P.q)) := by
  let U := Probability.PMF.uniformOfFintype (K P)
  let f := body P v ι A probe
  let test := fun h w => f h (Function.invFun (OkamotoSampledFork.packet P v h) w)
  change CloseTo (U.bind fun h => ((OkamotoClosedKey.keygen P t).run (P.elt h.val)).bind (test h))
    (U.bind fun h => U.bind fun b => U.bind fun a => f h (a,b)) _
  apply CloseTo.bind_right
  intro h _
  have paired (a b : K P) : test h (OkamotoSampledFork.packet P v h (a,b))=f h (a,b) := by
    dsimp only [test]
    rw [Function.leftInverse_invFun (OkamotoSampledFork.inj P v h)]
  have e := OkamotoClosedKey.loss P t v h (test h)
  change dist _ (U.bind fun a => U.bind fun b => test h (OkamotoSampledFork.packet P v h (a,b))) ≤ _ at e
  simp only [paired] at e
  rw [PMF.bind_comm U U (fun a b => f h (a,b))] at e
  exact Probability.closeTo_of_dist_le_ofReal (by simpa only [loss,Nat.cast_one,one_mul] using e)


theorem security (p : SigmaProtocol.Params) (J : ZMod P.q → Impl SigmaProtocol.sig) (M : Machine 5)
    (input : ZMod P.q × ZMod P.q → List Bool) (codec : Codec C (ZMod P.q) (ZMod P.q × ZMod P.q))
    (check : ZMod P.q × ZMod P.q → List Bool → C → List Bool → Bool) (t k : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let att := SigmaSingleActive.final M codec check
    let f := realProbe P v p J M input
    let ε := (attempt P ι att f true).toReal
    let δ := loss t M.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ)) ≤
      (sampledGame P v ι att f k true).toReal+δ+loss k 1 P.q := by
  intro att f ε δ
  have first := OkamotoSingleActive.security P v ι p J M input codec check t laws
  have second := abs_le.mp (event (show 0≤loss k 1 P.q by unfold loss; positivity) (close P v ι att f k))
  have cmp := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
    (dominates P v ι att f)
  change (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ))≤(OkamotoActive.game ι (1:ZMod P.q) att f true).toReal+δ at first
  linarith
end Foundations.OkamotoSingleSampled
