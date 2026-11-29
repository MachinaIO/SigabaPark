import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientBasisExchange

/-! Single exchanges have distinct underlying basis sets, independently of ordering. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset
open scoped Classical

/-- The selected row indices after exchanging one basis row for an outside row. -/
def exchangedBasisSet {h r : ℕ} (b : Fin r ↪ Fin h) (i : Fin h) (j : Fin r) :
    Finset (Fin h) := insert i ((univ.map b).erase (b j))

/-- Outside rows and removed basis positions can both be recovered from the exchanged set. -/
theorem exchangedBasisSet_injective {h r : ℕ} (b : Fin r ↪ Fin h) :
    Function.Injective (fun x : {i : Fin h // i ∉ Set.range b} × Fin r ↦
      exchangedBasisSet b x.1.1 x.2) := by
  intro x y he
  change exchangedBasisSet b x.1.1 x.2 = exchangedBasisSet b y.1.1 y.2 at he
  have hx : x.1.1 ∉ univ.map b := by simpa using x.1.2
  have hi : x.1.1 = y.1.1 := by
    have hm : x.1.1 ∈ exchangedBasisSet b y.1.1 y.2 := by
      rw [← he]
      exact mem_insert_self _ _
    rcases mem_insert.mp hm with H | H
    · exact H
    · exact False.elim (hx (mem_of_mem_erase H))
  have hj : x.2 = y.2 := by
    by_contra H
    have hbj : b x.2 ∈ univ.map b := mem_map.mpr ⟨x.2, mem_univ _, rfl⟩
    have hne : b x.2 ≠ b y.2 := fun e ↦ H (b.injective e)
    have hm : b x.2 ∈ exchangedBasisSet b y.1.1 y.2 :=
      mem_insert_of_mem (mem_erase.mpr ⟨hne, hbj⟩)
    rw [← he] at hm
    rcases mem_insert.mp hm with H | H
    · exact hx (H ▸ hbj)
    · exact (mem_erase.mp H).1 rfl
  exact Prod.ext (Subtype.ext hi) hj

/-- No single exchange with an outside row reproduces the original basis set. -/
theorem exchangedBasisSet_ne_original {h r : ℕ} (b : Fin r ↪ Fin h)
    (i : Fin h) (hi : i ∉ Set.range b) (j : Fin r) :
    exchangedBasisSet b i j ≠ univ.map b := by
  intro he
  have hm : i ∈ exchangedBasisSet b i j := mem_insert_self _ _
  rw [he] at hm
  exact hi (by simpa using hm)

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.exchangedBasisSet_injective
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.exchangedBasisSet_ne_original
