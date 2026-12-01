import Definitions.Def_Foundations_FDHGeneratedSlotLoss

open Foundations FDHGeneratedSlotLoss
open Classical SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptiveSlotTrace
open FDHAdaptiveVerification FDHAdaptiveOrigin FDHAdaptiveGuessLoss
open scoped ENNReal

/-- For an FDH permutation sampled with its key, the chosen ROM request slot is independent of the generated key and loses at most the machine clock plus one against the honest two-port signature interface. -/
theorem solution {K : Type} (h : ROM.Params) (allowed : Word → Bool) (kg : PMF K) (f inv : K → Word → Word)
    (permutation : ∀ k∈kg.support,(uniformWord h.outLen).map (f k)=uniformWord h.outLen)
    (inverse : ∀ k∈kg.support,Function.LeftInverse (inv k) (f k))
    (A : Machine 2) (input : K → Word) :
    ∃ j : Fin (A.time+1),prob (kg.bind (fun k => ProbOracleComp.runWith (real h allowed (inv k))
      (verified h allowed (f k) A (input k)) empty)) wins ≤
      (A.time+1 : ℕ)*prob (kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
        FDHAdaptiveGuess.atSlot h allowed (f k) accepted (some (f k x)) (verified h allowed (f k) A (input k)) j empty)) (·=true) := by
  exact FDHGeneratedSlotLoss.loss h allowed kg f inv permutation inverse A input
