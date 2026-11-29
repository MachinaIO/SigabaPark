import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientExchangeSets

/-! Counting distinct nonzero-pivot exchanges of an admissible coefficient basis. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset
open scoped Classical

abbrev ValidBasisExchange {h r : ℕ} (p : CoefficientEncoding h r) :=
  Σ i : {i : Fin h // i ∉ Set.range p.1}, {j : Fin r // p.2 i.1 j ≠ 0}

/-- Every outside row contributes at least two valid exchanges. -/
theorem validBasisExchange_card_ge {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) :
    2 * (h - r) ≤ Fintype.card (ValidBasisExchange p) := by
  have hout : Fintype.card {i : Fin h // i ∉ Set.range p.1} = h - r := by
    rw [Fintype.card_subtype_compl]
    simpa only [Fintype.card_fin] using congrArg (fun n ↦ h - n) (Fintype.card_range p.1)
  rw [Fintype.card_sigma]
  calc
    2 * (h - r) = ∑ _ : {i : Fin h // i ∉ Set.range p.1}, 2 := by rw [sum_const, card_univ, smul_eq_mul, hout, Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun i _ ↦ by
      simpa only [Fintype.card_subtype] using nonbasis_row_support_ge_two p hp i.1 i.2

/-- Nonzero-pivot exchanges yield distinct index sets. -/
theorem validBasisExchange_set_injective {h r : ℕ} (p : CoefficientEncoding h r) :
    Function.Injective (fun x : ValidBasisExchange p ↦
      exchangedBasisSet p.1 x.1.1 x.2.1) := by
  intro x y he
  have H := exchangedBasisSet_injective p.1 (a₁ := (x.1, x.2.1))
    (a₂ := (y.1, y.2.1)) he
  have hi := congrArg Prod.fst H
  cases x with
  | mk i j =>
    cases y with
    | mk k l =>
      dsimp at hi
      subst k
      have hj : j = l := Subtype.ext (congrArg Prod.snd H)
      subst l
      rfl

/-- The original basis and valid single exchanges supply at least 1+2(h-r) index sets. -/
theorem coefficient_basis_sets_card_ge {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) :
    1 + 2 * (h - r) ≤
      (insert (univ.map p.1) (univ.image (fun x : ValidBasisExchange p ↦
        exchangedBasisSet p.1 x.1.1 x.2.1))).card := by
  have hn : univ.map p.1 ∉ univ.image (fun x : ValidBasisExchange p ↦
      exchangedBasisSet p.1 x.1.1 x.2.1) := by
    intro H
    obtain ⟨x, _, hx⟩ := mem_image.mp H
    exact exchangedBasisSet_ne_original p.1 x.1.1 x.1.2 x.2.1 hx
  rw [card_insert_of_notMem hn, card_image_of_injective _ (validBasisExchange_set_injective p)]
  simpa only [card_univ] using Nat.add_le_add_left (validBasisExchange_card_ge p hp) 1 |>.trans_eq (Nat.add_comm _ _)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.coefficient_basis_sets_card_ge
