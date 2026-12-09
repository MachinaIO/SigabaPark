import Definitions.Def_Foundations_OPRFDHSenderView
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! # Final public hash in the malicious-sender OPRF2 experiment
For the fixed receiver input, the sender's transcript contains the cached
second-hash replies. A previously unseen coordinate gets a fresh uniform reply.
Replacing the output after a wrong response by an independent uniform hash
value costs at most Q divided by the number of nonzero exponents. -/
namespace Foundations.OPRFDHSenderView
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal
variable {F V Y : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype Fˣ]
  [Fintype Y] [Nonempty Y]

noncomputable def finishHash (cache : V → F → Option Y) (z : V × F) : PMF (V × Y) :=
  ((cache z.1 z.2).elim (uniformOfFintype Y) PMF.pure).map (Prod.mk z.1)

noncomputable def simulatedHash (a k : F) (respond : F → PMF (V × F))
    (cache : V → F → Option Y) :=
  (uniformOfFintype F).bind fun v => (respond v).bind fun z =>
    if z.2=v*k then finishHash cache (z.1,a*k)
    else (uniformOfFintype Y).map (Prod.mk z.1)

theorem final_privacy (a k : F) (respond : F → PMF (V × F)) (cache : V → F → Option Y)
    (Q : ℕ) (queries : ∀ v, (Finset.univ.filter (fun x => (cache v x).isSome)).card ≤ Q) :
    CloseTo ((run a k respond).bind (finishHash cache)) (simulatedHash a k respond cache)
      ((Q:ℝ≥0∞)*(Fintype.card Fˣ : ℝ≥0∞)⁻¹) := by
  classical
  rw [joint,ideal,PMF.bind_bind,simulatedHash]
  apply CloseTo.bind_right
  intro v _
  rw [PMF.bind_bind]
  apply CloseTo.bind_right
  intro z _
  split
  · rename_i hz
    rw [PMF.pure_bind]
    exact (CloseTo.refl _).mono (by positivity)
  · rename_i hz
    rw [PMF.bind_map]
    let good := {e : Fˣ | cache z.1 (a*k+(e:F))=none}
    let U := uniformOfFintype Fˣ
    have agree (e : Fˣ) (_ : e∈U.support) (he : e ∈ good) :
        finishHash cache (z.1,a*k+(e:F)) = (uniformOfFintype Y).map (Prod.mk z.1) := by
      change cache z.1 (a*k+(e:F))=none at he
      simp only [finishHash,he,Option.elim_none]
    have coupled := CoupledWithin.bind_of_eq_on good agree
    have count : (Finset.univ.filter (fun e : Fˣ => e ∈ goodᶜ)).card ≤ Q := by
      apply le_trans _ (queries z.1)
      apply Finset.card_le_card_of_injOn (fun e : Fˣ => a*k+(e:F))
      · intro e he
        have hh := (Finset.mem_filter.mp he).2
        change ¬ cache z.1 (a*k+(e:F))=none at hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Option.isSome_iff_ne_none.mpr hh⟩
      · intro e _ f _ eq
        exact Units.ext (add_left_cancel eq)
    apply CloseTo.mono (fun event => coupled.toOuterMeasure_le event)
    rw [show U=uniformOfFintype Fˣ from rfl,toOuterMeasure_uniformOfFintype]
    gcongr

end Foundations.OPRFDHSenderView
