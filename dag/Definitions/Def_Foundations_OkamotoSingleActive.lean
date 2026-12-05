import Definitions.Def_Foundations_SigmaSingleActive
import Definitions.Def_Foundations_OkamotoSampledFork

/-! Active Okamoto inversion with one native source table. Probe capture reaches
the source begin request, then the two impersonation continuations resume the
same configuration. The adaptive statistical charge is paid at the source
clock before the two continuations are sampled. -/
namespace Foundations.OkamotoSingleActive
open SigabaNeo Cslib Cslib.Probability DLog OkamotoActive SigmaImpersonation
open SigmaNativeProbeCapture SigmaNativeFinalResume
open scoped ENNReal
variable (P : ZpParams) [Fact P.q.Prime] (v : P.Valid)
abbrev K := ZMod P.q
abbrev Probe (S : Type) := (K P × K P) → (K P × K P) → PMF S
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ K P)
variable {S : Type} (A : Attack C (K P) S P.q)
noncomputable def attempt (f : Probe P S) :=
  Forking.accept ((Probability.PMF.uniformOfFintype (K P)).bind (coins (1:K P) f))
    (SigmaImpersonation.run (OkamotoActive.protocol ι (1:K P)) A)

theorem attempts {f g : Probe P S} {e : ℝ≥0∞} (cl : ∀ w y, CloseTo (f w y) (g w y) e) :
    CloseTo (attempt P ι A f) (attempt P ι A g) e := by
  apply CloseTo.bind_left
  apply CloseTo.bind_right
  intro b _
  apply CloseTo.bind_right
  intro h _
  apply CloseTo.bind_right
  intro a _
  exact (cl _ _).map _

theorem forks {f g : Probe P S} {e : ℝ≥0∞} (cl : ∀ w y,CloseTo (f w y) (g w y) e) :
    CloseTo (game ι (1:K P) A f) (game ι (1:K P) A g) e := by
  apply CloseTo.bind_right
  intro h _
  apply CloseTo.map
  apply CloseTo.bind_right
  intro b _
  apply CloseTo.bind_right
  intro a _
  apply CloseTo.map
  apply CloseTo.map
  apply CloseTo.bind_left
  exact (cl _ _).map _


theorem hiddenIdeal (h : K P) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig) (t : ℕ)
    (laws : Okamoto.ProtocolLaws P v h p t I) (M : Machine 5) (input : List Bool)
    (x x' : K P × K P) (y : K P) (hx : (Okamoto.rel P v h).rel x y) (hx' : (Okamoto.rel P v h).rel x' y) :
    sampled M input (OkamotoAdaptiveNonce.ideal P v h p I x y)=sampled M input (OkamotoAdaptiveNonce.ideal P v h p I x' y) := by
  rw [OkamotoAdaptiveWitness.ideal_oracle,OkamotoAdaptiveWitness.ideal_oracle]
  apply congrArg (PMF.bind _)
  funext bits
  exact SigmaSemanticSessions.run_eq p (OkamotoAdaptiveWitness.protocol P v h p I) x y x' (fun c hc =>
    (OkamotoAdaptiveWitness.ideal_view P v h p I t laws x y hx c hc).trans (OkamotoAdaptiveWitness.ideal_view P v h p I t laws x' y hx' c hc).symm)
    (scan M input bits (M.machine.initialConfig input)) [] (by simp)
noncomputable def realProbe (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (M : Machine 5)
    (input : K P × K P → List Bool) : Probe P (Option (Saved M)) :=
  fun w y => sampled M (input y) (SigmaProtocol.wiOracle (Okamoto.rel P v y.1) p (J y.1) w y.2)
noncomputable def idealProbe (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (M : Machine 5)
    (input : K P × K P → List Bool) : Probe P (Option (Saved M)) :=
  fun w y => sampled M (input y) (OkamotoAdaptiveNonce.ideal P v y.1 p (J y.1) w y.2)
open OkamotoAdaptiveFork (loss event)
theorem security (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (M : Machine 5)
    (input : K P × K P → List Bool) (codec : Codec C (K P) (K P × K P))
    (check : K P × K P → List Bool → C → List Bool → Bool) (t : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let att := SigmaSingleActive.final M codec check
    let f := realProbe P v p J M input
    let ε := (attempt P ι att f true).toReal
    let δ := loss t M.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ))≤(OkamotoActive.game ι (1:K P) att f true).toReal+δ := by
  intro att f ε δ
  let g := idealProbe P v p J M input
  let ε' := (attempt P ι att g true).toReal
  have e : ENNReal.ofReal δ=M.time*(OkamotoAdaptiveNonce.error P.q t+OkamotoAdaptiveNonce.error P.q t) := by
    dsimp only [δ,loss]
    rw [show 2*((2^t%P.q:ℕ):ℝ)/(2^t:ℕ)=(((2^t%P.q:ℕ):ℝ)/(2^t:ℕ))+(((2^t%P.q:ℕ):ℝ)/(2^t:ℕ)) by ring]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast]
    rfl
  have cl (w y : K P × K P) : CloseTo (f w y) (g w y) (ENNReal.ofReal δ) := by
    rw [e];exact nonce P v y.1 p (J y.1) t (laws _) M _ w y.2
  have d0 : 0≤δ := by dsimp [δ,loss];positivity
  have clos : |ε-ε'|≤δ := event d0 (attempts P ι att cl)
  have clos2 := event d0 (forks P ι att cl)
  have exactFork := honest_inversion ι (1:K P) att g (by intro a b e;simpa [smul_eq_mul] using e) (by
    intro w w' y hw hw'
    apply hiddenIdeal P v y.1 p (J y.1) t (laws _) M (input y)
    all_goals change _+y.1*_=y.2;simpa [OkamotoActive.protocol,smul_eq_mul,mul_comm] using ‹(OkamotoActive.protocol ι (1:K P)).rel _ y›)
  change (ε'^2-ε'/Fintype.card C)*(1-1/(P.q:ℝ))≤_ at exactFork
  have l : ε≤1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using PMF.coe_le_one (attempt P ι att f) true)
  have r : ε'≤1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using PMF.coe_le_one (attempt P ι att g) true)
  have e0 : 0≤ε := ENNReal.toReal_nonneg
  have e1 : 0≤ε' := ENNReal.toReal_nonneg
  have inv : 0≤(Fintype.card C:ℝ)⁻¹ := by positivity
  have inv1 : (Fintype.card C:ℝ)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr (by exact_mod_cast Fintype.card_pos (α:=C))
  have d : ε^2-ε/Fintype.card C-2*δ ≤ ε'^2-ε'/Fintype.card C := by
    have z := abs_le.mp clos
    rw [div_eq_mul_inv,div_eq_mul_inv]
    by_cases h : ε≤ε'
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤ε'+ε by positivity),
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr inv1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (show 0≤2-(ε+ε') by linarith),
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) inv]
  have q1 : 1≤(P.q:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P.q).one_le
  have pos : 0≤1-1/(P.q:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using q1))
  have z := (abs_le.mp clos2).1
  exact (mul_le_mul_of_nonneg_right d pos).trans (exactFork.trans (by linarith))
end Foundations.OkamotoSingleActive
