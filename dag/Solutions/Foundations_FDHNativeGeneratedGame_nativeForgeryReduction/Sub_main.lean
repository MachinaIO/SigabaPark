import Definitions.Def_Foundations_FDHNativeGeneratedGame

open Foundations FDHNativeGeneratedGame
open Classical SigabaNeo Cslib ROM FDHROM FDHNativeSigningJournal FDHGeneratedSlotLoss
open FDHAdaptiveVerification FDHAdaptiveGuess

/-- The actual generated-key ROM signature forgery advantage is at most the native machine clock plus one times the success of a single image-only adaptive FDH pivot experiment, under the primitive method laws. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (gen : ROMSignature.keyGen h p i empty=kg.map (fun k => (k,empty)))
    (f inv : (Word × Word) → Word → Word)
    (methods : ∀ k∈kg.support,Signing h p i k.2 (inv k) ∧ Verification h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*prob (kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
        FDHAdaptiveGuess.atSlot h (allowed p) (f k) accepted (some (f k x))
          (verified h (allowed p) (f k) A (encodeTuple [Signature.paramsWord p,k.1])) j empty)) (·=true) := by
  exact FDHNativeGeneratedGame.loss h p i kg gen f inv methods room A
