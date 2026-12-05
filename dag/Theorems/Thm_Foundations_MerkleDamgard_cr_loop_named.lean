import Definitions.Def_Foundations_MerkleDamgard_QPost

open SigabaNeo Foundations

/-- **Theorem 8.3 end to end with a named loss factor.** Unlike
`Foundations.MerkleDamgard.cr_explicit_loop` (`∃ C D` chosen after `q`, `k`, `λ`, which allows
`D := 2^k` and makes the security clause vacuous), the security condition names its factor: the
cost factor `wrapFactor q k λ implh (MDQ.postQ q k implh)` of the wrapper around the explicit
post-processing `MDQ.postQ` of `Def_Foundations_MerkleDamgard_QPost`, times
`500000 · cost(truncM q)`. The factor is a fixed function of `q, k, λ` and `implh`; it is at most
`W · cost(implh)^16` (`MDQ.wrapFactor_le`), but `W` and `cost(truncM q)` (a `fixM` table) are not
bounded polynomially in the parameters, so this is an explicit, not a uniform, statement. Only the
implementation cost constant `C` (an efficiency claim) is existential. -/
theorem Foundations.MerkleDamgard.cr_loop_named (q : MerkleDamgard.Params) (hq : q.Valid)
    (hn : 0 < q.chainLen) (k secBits : ℕ) :
    ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool),
      MerkleDamgard.CompressesBy q k implh f →
      CRHash.WellDefined (MerkleDamgard.hParams q k) implh →
      CRHash.CollisionResistant (MerkleDamgard.hParams q k) implh →
      2 ^ secBits * (MerkleDamgard.wrapFactor q k secBits implh (MerkleDamgard.MDQ.postQ q k implh) *
        (500000 * (MerkleDamgard.truncM q).cost)) ≤ 2 ^ k →
      ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f ∧
        CRHash.cost implMD ≤ C * CRHash.cost implh ^ 10 ∧
        CRHash.WellDefined (MerkleDamgard.mdParams q secBits) implMD ∧
        CRHash.CollisionResistant (MerkleDamgard.mdParams q secBits) implMD := by
  sorry
