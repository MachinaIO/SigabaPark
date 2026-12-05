import Definitions.Def_Foundations_SigmaActiveObservation
import Definitions.Def_Foundations_SigmaOrIDPublicView

/-! # The two-key generator and the original active identification experiment
A uniform side selects the witness for two independent key draws. The proof
retains the generated encodings and the saved configuration of the five-channel
adversary in the same joint distribution. -/
namespace Foundations.SigmaOrActiveKeys
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume
open SigmaAndClosed SigmaOrClosedABI
abbrev W := List Bool
noncomputable def placed {X Y : Type} (keys : PMF (X × Y)) : PMF (Sum X X × (Y × Y)) :=
  (PMF.uniformOfFintype Bool).bind fun b => (keys.map Prod.snd).bind fun y =>
    keys.map fun k => SigmaOrActive.place b k y
noncomputable def keys {X Y : Type} (gen : PMF (X × Y)) (enc : Y × Y → W) (secret : Sum X X → Y × Y → W) :=
  (placed gen).map fun v => (enc v.2,secret v.1 v.2)
theorem starts {X Y S : Type} (gen : PMF (X × Y)) (probe : Sum X X → Y × Y → PMF S) :
    (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins gen probe)=
      (placed gen).bind (fun v => (probe v.1 v.2).map (v.2,·)) := by
  unfold placed
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind _);funext b
  unfold SigmaOrActive.coins SigmaOrActive.start
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def]

theorem experiment {X Y S : Type} (gen : PMF (X × Y)) (enc : Y × Y → W) (secret : Sum X X → Y × Y → W)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 5) (keygen : ID.gen d I=keys gen enc secret)
    (probe : Sum X X → Y × Y → PMF S) (test : Y × Y → S → PMF Bool)
    (step : ∀ k∈(placed gen).support,
      SigmaOrPublicForkEvent.activeWin d I (enc k.2) (secret k.1 k.2) A=(probe k.1 k.2).bind (test k.2)) :
    (ID.exp d I .active A).map (fun v => v.2.won)=
      ((PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins gen probe)).bind (fun v => test v.1 v.2) := by
  unfold ID.exp
  rw [keygen,keys,PMF.bind_map,PMF.map_bind,starts,PMF.bind_bind]
  apply PMF.bind_congr_on_support
  intro k hk
  rw [PMF.bind_map]
  exact step k hk

end Foundations.SigmaOrActiveKeys
