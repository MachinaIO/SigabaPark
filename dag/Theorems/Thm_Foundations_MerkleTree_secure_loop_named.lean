import Definitions.Def_Foundations_MerkleTree_PostLoop

open SigabaNeo Foundations

/-- **Theorem 8.8 end to end with a named loss factor.** Unlike
`Foundations.MerkleTree.secure_explicit_loop` (`∃ C D` chosen after `q`, `k`, `λ`, which allows
`D := 2^k` and makes the security clause vacuous), the security condition names its factor: the
cost factor `wrapFactor q k λ implh (MTQ.postQL q k implh)` of the collision finder around the
explicit post-processing `MTQ.postQL` of `Def_Foundations_MerkleTree_PostLoop`, times
`500000 · cost(truncM q)`. The factor is a fixed function of `q, k, λ` and `implh`; it is at most
`W · cost(implh)^16` (`MTQ.wrapFactor_le`), but `W` and `cost(truncM q)` (a `fixM` table) are not
bounded polynomially in the parameters, so this is an explicit, not a uniform, statement. Only the
implementation cost constant `C` (an efficiency claim) is existential. -/
theorem Foundations.MerkleTree.secure_loop_named (q : MerkleTree.Params) (k secBits : ℕ) :
    ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleTree.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleTree.hParams q k) implh →
      CRHash.CollisionResistant (MerkleTree.hParams q k) implh →
      0 < q.digestLen →
      2 ^ secBits * (MerkleTree.wrapFactor q k secBits implh (MerkleTree.MTQ.postQL q k implh) *
        (500000 * (MerkleTree.truncM q).cost)) ≤ 2 ^ k →
      ∃ implADS : Impl ADS.sig, MerkleTree.IsMT q k secBits implh implADS f ∧
        (implADS.machine ADS.Alg.setup).cost ≤ C * CRHash.cost implh ∧
        (implADS.machine ADS.Alg.hash).cost ≤ C * CRHash.cost implh ^ 12 ∧
        (implADS.machine ADS.Alg.prove).cost ≤ C * CRHash.cost implh ^ 12 ∧
        ADS.Correct (MerkleTree.adsParams q secBits) implADS ∧
        ADS.Secure (MerkleTree.adsParams q secBits) implADS := by
  sorry
