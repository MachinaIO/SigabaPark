import Definitions.Def_Foundations_SubsetSumPRG

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib SubsetSumPRG

theorem solution (p : PRG.Params) {q : ℕ} [NeZero q] (hq : q≤2^p.outLen) (a : Fin p.seedLen → ZMod q) :
    let im := impl p q (List.ofFn (fun i => (a i).val))
    PRG.WellFormed p im ∧ PRG.cost im ≤ budget p ∧ ∀ s : Fin p.seedLen → Bool,
      PRG.gen p im (List.ofFn s) = PMF.pure (toBits p.outLen (BitString.SubsetSum.hash a s).val) := by
  exact ⟨wellFormed p hq a,cost p q _ (by simp),law p hq a⟩
