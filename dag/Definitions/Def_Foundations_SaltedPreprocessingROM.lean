import Definitions.Def_Foundations_ROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-! # Salted inversion with offline advice (Definition 18.3)
The offline phase has access to the entire ideal function. Only its fixed-length advice
survives into the online phase, which can query the same function adaptively.
The final verifier accepts any preimage at the sampled salt. -/
namespace Foundations.SaltedPreprocessingROM
open Cslib Cslib.Probability.PMF SigabaNeo
variable {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

abbrev Online (D S Y : Type) := ProbOracleComp (fun _ : D × S => Y) D

noncomputable def game (ell : ℕ) (offline : (D × S → Y) → PMF (Fin ell → Bool))
    (online : (Fin ell → Bool) → Y → S → Online D S Y) : PMF Bool :=
  (uniformOfFintype (D × S → Y)).bind fun H =>
    (offline H).bind fun L => (uniformOfFintype (D × S)).bind fun z =>
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (H q)))
        (online L (H z) z.2)).map fun w => decide (H (w,z.2) = H z)

/-- When the dictionary has a single password the verifier always accepts the no-query
strategy, irrespective of salt size, hash length and the contents of the advice. -/
theorem singleton_zero_queries (ell : ℕ)
    (off : (Unit × S → Y) → PMF (Fin ell → Bool)) :
    game ell off (fun _ _ _ => (pure () : ProbOracleComp (fun _ : Unit × S => Y) Unit)) = PMF.pure true := by
  unfold game
  simp [PMF.map_const,PMF.bind_const]

open scoped ENNReal

/-- Uniformly sampling the hidden password already gives any fixed guess its diagonal
probability, even when the verifier also accepts collisions. -/
theorem fixed_guess (ell : ℕ) (off : (D × S → Y) → PMF (Fin ell → Bool)) (w : D) :
    (Fintype.card D : ℝ≥0∞)⁻¹ ≤ game ell off
      (fun _ _ _ => (pure w : ProbOracleComp (fun _ : D × S => Y) D)) true := by
  unfold game
  apply le_bind_apply_on_support
  intro H _
  apply le_bind_apply_on_support
  intro L _
  let μ := uniformOfFintype (D × S)
  have hdiag : μ.toOuterMeasure {z : D × S | z.1=w} = (Fintype.card D : ℝ≥0∞)⁻¹ := by
    change μ.toOuterMeasure (Prod.fst ⁻¹' {w}) = _
    rw [← PMF.toOuterMeasure_map_apply,show μ.map Prod.fst = uniformOfFintype D from
      uniformOfFintype_prod_map_fst,PMF.toOuterMeasure_apply_singleton,uniformOfFintype_apply]
  have he : {z : D × S | z.1=w} ⊆ {z | decide (H (w,z.2)=H z)=true} := by
    rintro ⟨d,s⟩ hd
    change d=w at hd; subst d; simp
  have bound : μ.toOuterMeasure {z : D × S | z.1=w} ≤ μ.toOuterMeasure {z | decide (H (w,z.2)=H z)=true} := μ.toOuterMeasure.mono he
  rw [hdiag] at bound
  change _ ≤ (μ.bind _) true
  have point : μ.toOuterMeasure {z | decide (H (w,z.2)=H z)=true} =
      (μ.map (fun z => decide (H (w,z.2)=H z))) true := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rfl
  rw [point] at bound
  simpa only [OracleComp.interpret_pure,Probability.PMF.monad_pure_eq_pure,PMF.pure_map,PMF.map,PMF.pure_bind,Function.comp_def] using bound

end Foundations.SaltedPreprocessingROM
