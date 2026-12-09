import Definitions.Def_Foundations_SigmaActiveRawFork
import Definitions.Def_Foundations_SigmaStoredOrSide
import Definitions.Def_Foundations_SigmaOrActiveKeys

/-! # Returning the unknown branch's witness
The input is an independent public challenge. Only the other branch's key
pair is sampled locally. The output is the payload of the native OR extractor;
validity is tested by the one-way challenger after the inverter returns. -/
namespace Foundations.SigmaOrRawSide
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeFinalResume SigmaOrClosedABI SigmaActiveVerdict
abbrev Word := List Bool
abbrev Probe (R : Relation) (A : Machine 5) := Sum R.X R.X → R.Y × R.Y → PMF (Option (Saved A))
noncomputable def invert (R : Relation) (p : Params) (J : Impl sig) (A : Machine 5)
    (check : R.Y × R.Y → Check p.chalLen) (keys : PMF (R.X × R.Y)) (probe : Probe R A) (challenge : R.Y) :=
  (PMF.uniformOfFintype Bool).bind fun side =>
    (SigmaOrActive.start keys probe side challenge).bind fun u =>
      (SigmaActiveRawFork.fork (relation R R) p J A check u).map List.tail
open Classical in
noncomputable def game (R : Relation) (p : Params) (J : Impl sig) (A : Machine 5)
    (check : R.Y × R.Y → Check p.chalLen) (keys : PMF (R.X × R.Y)) (probe : Probe R A) :=
  (keys.map Prod.snd).bind fun y => (invert R p J A check keys probe y).map (fun w => decide (R.IsWitWord w y))

open Classical in
private theorem classify (R : Relation) (b : Bool) (y : R.Y × R.Y) (w : Word) :
    (PMF.pure (SigmaSelection.test true b (SigmaStoredOrSide.label R (y,w)))) true ≤
      (PMF.pure (decide (R.IsWitWord w.tail (SigmaOrActive.target b y)))) true := by
  by_cases hit : SigmaSelection.test true b (SigmaStoredOrSide.label R (y,w))=true
  · cases h : SigmaStoredOrSide.label R (y,w) with
    | none => simp [SigmaSelection.test,h] at hit
    | some i =>
      have eq : b=i := by simpa [SigmaSelection.test,h] using hit
      subst i
      simp [SigmaSelection.test,hit,SigmaStoredOrSide.correct R y w b h,SigmaOrActive.target]
  · simp [Bool.eq_false_iff.mpr hit]

open Classical in
theorem side (R : Relation) (p : Params) (J : Impl sig) (A : Machine 5)
    (check : R.Y × R.Y → Check p.chalLen) (keys : PMF (R.X × R.Y)) (probe : Probe R A) :
    SigmaSelection.trial (fun b => SigmaActiveRawFork.results (relation R R) p J A check
        (SigmaOrActive.coins keys probe b)) (SigmaStoredOrSide.label R) true true ≤
      game R p J A check keys probe true := by
  unfold game invert SigmaSelection.trial SigmaActiveRawFork.results SigmaOrActive.coins
  simp only [PMF.bind_bind,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_comm (keys.map Prod.snd) (PMF.uniformOfFintype Bool)]
  apply SigmaMachineRewind.mono_bind
  intro b _
  apply SigmaMachineRewind.mono_bind
  intro y _
  apply SigmaMachineRewind.mono_bind
  intro u hu
  have eq := SigmaOrActive.start_target keys probe b y u hu
  simp only [←PMF.bind_pure_comp]
  apply SigmaMachineRewind.mono_bind
  intro w _
  simpa only [eq,Function.comp_apply] using classify R b u.1 w

open Classical in
theorem lower (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound (relation R R) p J)
    (A : Machine 5) (check : R.Y × R.Y → Check p.chalLen) (keys : PMF (R.X × R.Y)) (probe : Probe R A)
    (valid : ∀ y t c z,check y t c z=true → Accepting (R:=relation R R) p J y t (List.ofFn c) z)
    (shared : ∀ b,SigmaOrActive.coins keys probe b=SigmaOrActive.coins keys probe false) :
    let ε := (SigmaActiveRawFork.once A check (SigmaOrActive.coins keys probe false) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤ (game R p J A check keys probe true).toReal := by
  intro ε
  let D := fun b => SigmaActiveRawFork.results (relation R R) p J A check (SigmaOrActive.coins keys probe b)
  have h := SigmaActiveRawFork.sound (relation R R) p J ss A check (SigmaOrActive.coins keys probe false) valid
  have labels : (D false).map (fun w => (SigmaStoredOrSide.label R w).isSome) =
      (D false).map (fun k => decide ((relation R R).IsWitWord k.2 k.1)) := by
    apply PMF.map_congr_on_support
    intro w _
    by_cases ok : (relation R R).IsWitWord w.2 w.1 <;> simp [SigmaStoredOrSide.label,ok]
  have sep := SigmaSelection.independent_trial D false (fun b => congrArg (SigmaActiveRawFork.results (relation R R) p J A check) (shared b)) (SigmaStoredOrSide.label R) true
  rw [labels] at sep
  have result := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (side R p J A check keys probe)
  change (SigmaSelection.trial D _ true true).toReal ≤ _ at result
  rw [sep,ENNReal.toReal_mul] at result
  simp only [SigmaSelection.factor,ite_true,Fintype.card_bool,Nat.cast_ofNat,ENNReal.toReal_inv,ENNReal.toReal_ofNat] at result
  exact ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans_eq (div_eq_mul_inv ..)).trans result
end Foundations.SigmaOrRawSide
