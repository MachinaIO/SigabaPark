import Definitions.Def_Foundations_FDHReachableGame

open Foundations FDHDynamicGame
open SigabaNeo Cslib ROM FDHDynamicSlot FDHDynamicExtraction FDHAdaptiveVerification
open FDHReachableGame
open Foundations.FDHDynamicGame

/-- Generated-key ROM forgery is bounded by the runtime image-only simulation returning the original adversary output, with the clock plus one query loss under method laws on well-sized hash tables. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (gen : ROMSignature.keyGen h p i empty=kg.map (fun k => (k,empty)))
    (f inv : (Word × Word) → Word → Word)
    (methods : ∀ k∈kg.support,Signs h p i k.2 (inv k) ∧ Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*prob (histories h p A kg f j) (FDHDynamicGame.inverts f) := by
  exact FDHReachableGame.loss h p i kg gen f inv methods room A
