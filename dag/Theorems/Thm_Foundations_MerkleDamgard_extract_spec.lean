import Definitions.Def_Foundations_Impl_MerkleDamgard

open SigabaNeo Foundations

theorem Foundations.MerkleDamgard.extract_spec (q : MerkleDamgard.Params) (hq : q.Valid)
    (f : List Bool → List Bool)
    (hf : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (f x).length = q.chainLen)
    (M M' : List Bool) (hM : M.length ≤ q.maxLen) (hM' : M'.length ≤ q.maxLen) (hne : M ≠ M')
    (hcol : MerkleDamgard.mdHash q f M = MerkleDamgard.mdHash q f M') :
    ∃ x y : List Bool, MerkleDamgard.extract q f M M' = some (x, y) ∧ x ≠ y ∧
      x.length = q.chainLen + q.blockLen ∧ y.length = q.chainLen + q.blockLen ∧ f x = f y := by
  sorry
