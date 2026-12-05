import Definitions.Def_Foundations_OkamotoAdaptiveWitness

/-! The adaptive probe is sampled once before the two final impersonation
runs. Its statistical loss therefore enters the fork once. -/
namespace Foundations.OkamotoAdaptiveFork
open SigabaNeo Cslib Cslib.Probability DLog OkamotoActive SigmaImpersonation
open scoped ENNReal

variable (P : ZpParams) [Fact P.q.Prime] (v : P.Valid)
abbrev K := ZMod P.q
abbrev Probe := (K P × K P) → (K P × K P) → PMF (List Bool)
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ K P)
variable (A : Attack C (K P) (List Bool) P.q)
noncomputable def attempt (f : Probe P) :=
  Forking.accept ((Probability.PMF.uniformOfFintype (K P)).bind (coins (1:K P) f))
    (SigmaImpersonation.run (OkamotoActive.protocol ι (1:K P)) A)

theorem attempts {f g : Probe P} {e : ℝ≥0∞} (cl : ∀ w y, CloseTo (f w y) (g w y) e) :
    CloseTo (attempt P ι A f) (attempt P ι A g) e := by
  apply CloseTo.bind_left
  apply CloseTo.bind_right
  intro b _
  apply CloseTo.bind_right
  intro h _
  apply CloseTo.bind_right
  intro a _
  exact (cl _ _).map _

theorem forks {f g : Probe P} {e : ℝ≥0∞} (cl : ∀ w y,CloseTo (f w y) (g w y) e) :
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

noncomputable def idealP (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) : Probe P :=
  fun w y => (B.runWith (OkamotoAdaptiveNonce.ideal P v y.1 p (J y.1) w y.2)
    (encodeTuple [SigmaProtocol.paramsWord (Okamoto.rel P v y.1) p,(Okamoto.rel P v y.1).encY y.2]) []).map Prod.fst

noncomputable def loss (t T : ℕ) (q : ℕ) : ℝ := T*(2*((2^t%q : ℕ):ℝ)/(2^t:ℕ))

theorem probes (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) (w y : K P × K P) :
    CloseTo (OkamotoProbeGame.probe P v p J B w y) (idealP P v p J B w y) (ENNReal.ofReal (loss t B.time P.q)) := by
  have e : ENNReal.ofReal (loss t B.time P.q)=B.time*(OkamotoAdaptiveNonce.error P.q t+OkamotoAdaptiveNonce.error P.q t) := by
    rw [loss,show 2*((2^t%P.q:ℕ):ℝ)/(2^t:ℕ)=
      (((2^t%P.q:ℕ):ℝ)/(2^t:ℕ))+(((2^t%P.q:ℕ):ℝ)/(2^t:ℕ)) by ring]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast]
    rfl
  rw [e]
  exact (OkamotoAdaptiveNonce.run P v y.1 p (J y.1) w y.2 t (laws _) B _ []).map Prod.fst

theorem event {μ ν : PMF Bool} {e : ℝ} (he : 0≤e) (cl : CloseTo μ ν (ENNReal.ofReal e)) :
    |(μ true).toReal-(ν true).toReal|≤e := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using cl.abs_toReal_sub_le he {true}

theorem security (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let f := OkamotoProbeGame.probe P v p J B
    let ε := ((attempt P ι A f) true).toReal
    let δ := loss t B.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ)) ≤ (OkamotoProbeGame.game P v ι A p J B true).toReal+δ := by
  intro f ε δ
  let g := idealP P v p J B
  let ε' := ((attempt P ι A g) true).toReal
  have cl := probes P v p J B t laws
  have d0 : 0≤δ := by dsimp [δ,loss];positivity
  have clos : |ε-ε'|≤δ := event d0 (attempts P ι A cl)
  have clos2 := event d0 (forks P ι A cl)
  have exactFork := honest_inversion ι (1:K P) A g (by intro a b e;simpa [smul_eq_mul] using e) (by
    intro w w' y hw hw'
    apply OkamotoAdaptiveWitness.independent P v y.1 p (J y.1) t (laws _)
    all_goals change _+y.1*_=y.2;simpa [OkamotoActive.protocol,smul_eq_mul,mul_comm] using ‹(OkamotoActive.protocol ι (1:K P)).rel _ y›)
  change (ε'^2-ε'/Fintype.card C)*(1-1/(P.q:ℝ))≤_ at exactFork
  have l : ε≤1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using PMF.coe_le_one (attempt P ι A f) true)
  have r : ε'≤1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using PMF.coe_le_one (attempt P ι A g) true)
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
  have top := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (OkamotoProbeGame.dominates P v ι A p J B)
  exact (mul_le_mul_of_nonneg_right d pos).trans (exactFork.trans (by
    have z := (abs_le.mp clos2).1
    dsimp only [f,g] at *
    linarith))

end Foundations.OkamotoAdaptiveFork
