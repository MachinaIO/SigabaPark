import Definitions.Def_Foundations_FDHTargetEmbedding
import Definitions.Def_Foundations_Signature

open Foundations SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding

/-- In the ROM, every fresh forgery at a designated programmed FDH message yields a preimage of the supplied challenge. The public handler receives only the image and can answer all other adaptive signing and hash requests. This fixed-message planting step has zero statistical loss. -/
theorem Foundations.FDHTargetEmbedding.unsignedForgery (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (m x input : Word)
    (valid : m.length ≤ h.maxInput) (A : Machine 2) :
    prob (A.runWith (simulated h allowed f) input (seeded empty m x)) (fun r =>
      f r.1 = f x ∧ m ∉ r.2.schemeLog) ≤
    prob (A.runWith (handler h allowed f m (f x) []) input empty) (fun r => f r.1 = f x) := by sorry
