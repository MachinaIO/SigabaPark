import Definitions.Def_Foundations_ThresholdBLSAccountInstalled
import Definitions.Def_Foundations_ThresholdBLSFixedGame

/-! Average the compiled accountable machine over ordinary BLS keys and the shared hash oracle, with a bounded-sampling loss for the nonvictim keys. -/
namespace Foundations.ThresholdBLSAccountAverage
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSAccountInstalled
open Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
variable {n : ℕ} (v : Fin (n+1))

theorem draw {Y : Type} (test : (Fin (n+1) → F P) → PMF Y) :
    (BLSGroupROM.uniformScalar P).bind (fun k => (uniformOfFintype (Fin n → F P)).bind (fun r =>
      test (keys P v (field P k) r)))=(uniformOfFintype (Fin (n+1) → F P)).bind test := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => F P) v
  conv_rhs => rw [←uniformOfFintype_map_equiv e,PMF.bind_map,←uniformOfFintype_prod,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]
  rw [←uniformOfFintype_map_equiv (ThresholdBLSRoster.equiv P),PMF.bind_map]
  rfl

theorem bound (state : W) (A : Machine 2) (threshold Q t : ℕ) :
    ThresholdBLSCoins.survival t ^ n *
      prob ((pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
        (uniformOfFintype (Fin (n+1) → F P)).bind fun a => play P code v state A threshold Q a (field P ∘ H)) (·=true) ≤
    prob (BLSForgery.experiment P code Q (machine P v state A t)) (BLSMarking.eligible Q) := by
  classical
  let μ := BLSGroupROM.uniformScalar P
  let ν := pi (fun _ : M => BLSGroupROM.uniformScalar P)
  let f := fun k H r => play P code v state A threshold Q (keys P v (field P k) r) (field P ∘ H)
  have source : (ν.bind fun H => (uniformOfFintype (Fin (n+1) → F P)).bind fun a =>
      play P code v state A threshold Q a (field P ∘ H)) =
      μ.bind fun k => ν.bind fun H => (uniformOfFintype (Fin n → F P)).bind (f k H) := by
    rw [PMF.bind_comm μ]
    apply congrArg (PMF.bind ν);funext H; exact (draw P v _).symm
  rw [source,ThresholdBLSFixedGame.commute μ ν]
  have loss := ThresholdBLSCoins.event P t (fun r : Fin n → F P => μ.bind fun k => ν.bind fun H => f k H r) (·=true)
  rw [Fintype.card_fin] at loss
  apply loss.trans
  rw [←ThresholdBLSFixedGame.commute μ ν]
  apply ThresholdBLSEvent.bind_mono μ
  intro k _
  apply ThresholdBLSEvent.bind_mono ν
  intro H _
  have h := installed P code v state A threshold Q t (field P k) (field P ∘ H)
  have hh : ThresholdBLSLinear.scalar P ∘ (field P ∘ H)=H := funext fun _ => scalar_field P _
  have hk : (field P k).val=k.val := congrArg Fin.val (scalar_field P k)
  let run := (machine P v state A t).runWith (BLSForgery.handler P code Q k H) (P.val.g2 k.val) []
  let finish := fun z : W × List M => BLSForgery.finish P code k H z.1 z.2
  change _ ≤ prob (run.bind (fun z => PMF.pure (finish z))) _
  rw [show run.bind (fun z => PMF.pure (finish z))=run.map finish from PMF.bind_pure_comp ..]
  simpa only [f,run,finish,scalar_field,hh,hk] using h

end Foundations.ThresholdBLSAccountAverage
