import Definitions.Def_RouterBlockAssumption
import Mathlib

theorem AdvancedEncryption.WE.RouterAudit.variable_cost {ι : Type} (s : Finset ι) (B : ι → SigabaNeo.Machine) (gap : ι → ℝ)
    (adv : ℝ) (h : ℕ) (hard : RouterBlockCandidate.singleBlock128.HardAt () h)
    (exactGap : ∀ i ∈ s, gap i ^ 2 ≤ (RouterBlockCandidate.singleBlock128.problem ()).gain (B i))
    (tel : |adv| ≤ ∑ i ∈ s, |gap i|) :
    (2:ℝ)^h * adv^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((B i).cost : ℝ) := by
  sorry
