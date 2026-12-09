import Definitions.Def_Foundations_ThresholdBLSRosterMarginal
import Definitions.Def_Foundations_ThresholdBLSAccountAverage

/-! Invalid first-stage choices contribute zero and every valid choice has the honest joint distribution after averaging the challenge key. -/
namespace Foundations.ThresholdBLSAccountChoices
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

theorem parsed (cap : Limits) (raw : W) (c : Choice) (h : parse cap raw=some c) :
    c.word=raw ∧ c.n≤cap.roster ∧ c.d≤cap.dimension ∧ c.bits.length=c.n := by
  unfold ThresholdBLSSource.parse at h
  simp only [Bind.bind,Option.bind] at h
  split at h <;> simp_all
  obtain ⟨valid,rfl⟩ := h
  exact valid

open Classical in
noncomputable def play (A : Adversary) (c : Choice) (v : Fin c.n) (a : Fin c.n → F P) (H : M → F P) (Q : ℕ) :=
  let view := ThresholdBLSAccountSource.view P c (fun i => P.val.g2 (a i).val) (ThresholdBLSFraming.leak P v a)
  (A.attack.runWith (BLSForgery.handler P code Q (ThresholdBLSLinear.scalar P (a v)) (ThresholdBLSLinear.scalar P ∘ H)) view []).map
    (fun z => decide (ThresholdBLSFraming.won P v c.d a H (ThresholdBLSAccountSource.output code c.n z.1,z.2)))

noncomputable def trial (A : Adversary) (cap : Limits) (raw : W) (k : BLSGroupROM.Scalar P)
    (H : M → BLSGroupROM.Scalar P) (Q : ℕ) (r : Fin cap.roster → F P) : PMF Bool :=
  match parse cap raw with
  | none => PMF.pure false
  | some c => match ThresholdBLSAccountSource.victim c with
    | none => PMF.pure false
    | some v => if hn : c.n≤cap.roster then
        play P code A c v (ThresholdBLSRosterView.keys P c v hn (field P k) r) (field P ∘ H) Q else PMF.pure false

theorem honest (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    ThresholdBLSAccountSource.experiment P code A cap input Q=
      (A.select.run input).bind fun raw => (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
      (BLSGroupROM.uniformScalar P).bind fun k => (uniformOfFintype (Fin cap.roster → F P)).bind
        (fun r => trial P code A cap raw k H Q r) := by
  unfold ThresholdBLSAccountSource.experiment start
  rw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext raw
  cases hc : parse cap raw with
  | none => simp [trial,hc]
  | some c =>
    cases hv : ThresholdBLSAccountSource.victim c with
    | none => simp [trial,hc,hv]
    | some v =>
      have hn := (parsed cap raw c hc).2.1
      simp only [trial,hc,hv,dif_pos hn,Function.comp_apply]
      apply congrArg (PMF.bind _)
      funext H
      exact (ThresholdBLSRosterMarginal.roster P c v hn (fun a => play P code A c v a (field P ∘ H) Q)).symm

end Foundations.ThresholdBLSAccountChoices
