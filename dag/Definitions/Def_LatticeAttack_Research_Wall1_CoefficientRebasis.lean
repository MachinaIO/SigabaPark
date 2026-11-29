import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientExchangeCount

/-! Admissible reconstruction encodings can use any independent selection of coefficient rows. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset Matrix AffineCoefficientPartition RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Changing the coefficient basis preserves distinctness, normalization, and all coordinates. -/
theorem exists_rebasis_encoding {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) (a : Fin r ↪ Fin h)
    (ha : LinearIndependent (ZMod 3329) (fun j ↦ p.2 (a j)))
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : reconstructs p.1 p.2 e) :
    ∃ c, (a,c) ∈ admissibleEncodings h r ∧ reconstructs a c e := by
  obtain ⟨hinj, hn, hb⟩ := (mem_filter.mp hp).2
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun j ↦ p.2 (a j)) ha
    (by simp : Fintype.card (Fin r) = Module.finrank (ZMod 3329) (Fin r → ZMod 3329))
  have hbe (j : Fin r) : b j = p.2 (a j) := by
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) j
  let c : Fin h → Fin r → ZMod 3329 := fun i j ↦ b.repr (p.2 i) j
  have hc (i : Fin h) : ∑ j, c i j • p.2 (a j) = p.2 i := by
    simpa only [c, ← hbe] using b.sum_repr (p.2 i)
  have hci : Function.Injective c := by
    intro i j hij
    apply hinj
    rw [← hc i, ← hc j, hij]
  have hcn (i : Fin h) : ∑ j, c i j = 1 := by
    have H := congrArg (fun v : Fin r → ZMod 3329 ↦ ∑ k, v k) (hc i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at H
    rw [sum_comm] at H
    simpa only [← mul_sum, hn, mul_one] using H
  have hcb (j : Fin r) : c (a j) = Pi.single j 1 := by
    funext k
    change b.repr (p.2 (a j)) k = _
    rw [← hbe, b.repr_self]
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  refine ⟨c, mem_filter.mpr ⟨mem_univ _, hci, hcn, hcb⟩, ?_⟩
  intro l i
  rw [he l i]
  conv_rhs => arg 2; ext j; rw [he l (a j)]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul]
  have H := congrFun (hc i) k
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrArg (fun z ↦ z * (rawFullVector (e (p.1 k)).val l : ZMod 3329)) H.symm

/-- Replacing one selected index by an outside index remains an embedding. -/
def exchangeEmbedding {h r : ℕ} (a : Fin r ↪ Fin h) (i : Fin h)
    (hi : i ∉ Set.range a) (j : Fin r) : Fin r ↪ Fin h :=
  ⟨Function.update (fun k ↦ a k) j i, by
    intro k l H
    by_cases hk : k = j
    · subst k
      by_cases hl : l = j
      · exact hl.symm
      · simp only [Function.update_self, Function.update_of_ne hl] at H
        exact False.elim (hi ⟨l, H.symm⟩)
    · by_cases hl : l = j
      · subst l
        simp only [Function.update_self, Function.update_of_ne hk] at H
        exact False.elim (hi ⟨k, H⟩)
      · simp only [Function.update_of_ne hk, Function.update_of_ne hl] at H
        exact a.injective H⟩

/-- Every valid exchange admits an actual admissible encoding of the same tuple. -/
theorem exists_exchange_encoding {h r : ℕ} (p : CoefficientEncoding h r)
    (hp : p ∈ admissibleEncodings h r) (x : ValidBasisExchange p)
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : reconstructs p.1 p.2 e) :
    ∃ c, (exchangeEmbedding p.1 x.1.1 x.1.2 x.2.1, c) ∈ admissibleEncodings h r ∧
      reconstructs (exchangeEmbedding p.1 x.1.1 x.1.2 x.2.1) c e := by
  apply exists_rebasis_encoding p hp _ _ e he
  have H := coefficient_exchange_independent (p.2 x.1.1) x.2.1 x.2.2
  rw [← coefficient_selected_exchange p hp x.1.1 x.2.1] at H
  exact H

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.exists_rebasis_encoding

#print axioms SigabaNeo.Wall1.SlackMomentCertificate.exists_exchange_encoding
