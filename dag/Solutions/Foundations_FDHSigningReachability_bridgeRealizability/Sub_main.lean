import Definitions.Def_Foundations_FDHSigningReachability

open Foundations SigabaNeo Cslib ROM FDHNativeSigningJournal

/-- For every native ROM signature implementation, a nonempty admissible message domain is incompatible with the unrestricted signing and inverse assumptions of the generated-key FDH bridge. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (f inv : (Word × Word) → Word → Word)
    (messages : p.msgLens.Nonempty) (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) :
    ¬ (∀ k∈kg.support, Signing h p i k.2 (inv k) ∧ FDHNativeGeneratedGame.Verification h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k)) := by
  exact FDHSigningReachability.bridge h p i kg f inv messages room
