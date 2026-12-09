import Definitions.Def_Foundations_DistinctECB

open Foundations SigabaNeo Cslib Foundations.DistinctECB Foundations.PRFOutputBlocks

theorem Foundations.DistinctECB.fixed_messages (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (hc : BlockCipher.Correct p E)
    (t : ℕ) (es : Bool → Fin t ↪ BitString p.blockLen) (A : Machine) :
    let real := fun b => A.acceptProb ((ciphertext p t (es b) (BlockCipher.realPerm p E)).map (frame p t))
    ∃ b : Bool, let B := wrapper p t (es b) A
      |real false-real true| ≤ 2*|outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p E) B) -
        outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) B)| ∧
      B.cost ≤ Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t (es b)*A.cost := by
  sorry
