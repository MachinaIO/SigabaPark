import Definitions.Def_LatticeAttack_Research_Wall1_RawInputTupleProbability
import Definitions.Def_LatticeAttack_Research_Wall1_RawInputProbability
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourthMomentExact

set_option autoImplicit true

/-! Candidate quadruples over distinct inputs form a product of input fibers. -/
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset OrderedFiberTuples ControlledPlane TerminalProjection
open scoped Classical

def quadrupleInputFiberEquiv {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 4 → Fin k → ℤ) (hs : Function.Injective s) :
    ↥((distinctInputQuadruples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s)) ≃
      ((i : Fin 4) → ↥(T.filter fun z ↦ z.2 = s i)) where
  toFun e i := ⟨(e.val i).val, mem_filter.mpr ⟨(e.val i).property,
    congrFun (mem_filter.mp e.property).2 i⟩⟩
  invFun f :=
    let e : orderedTuples T 4 :=
      ⟨fun i ↦ ⟨(f i).val, (mem_filter.mp (f i).property).1⟩, by
        intro i j hij
        apply hs
        have he := congrArg (fun z : T ↦ z.val.2) hij
        exact (mem_filter.mp (f i).property).2.symm.trans
          (he.trans (mem_filter.mp (f j).property).2)⟩
    have hin : (fun i ↦ (e i).val.2) = s :=
      funext (fun i ↦ (mem_filter.mp (f i).property).2)
    ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hin.symm ▸ hs⟩, hin⟩⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl
  right_inv f := by
    funext i
    rfl

theorem quadrupleInputFiber_card {k : ℕ} (T : Finset (Candidate k))
    (s : Fin 4 → Fin k → ℤ) (hs : Function.Injective s) :
    ((distinctInputQuadruples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s)).card =
      ∏ i : Fin 4, (T.filter fun z ↦ z.2 = s i).card := by
  simpa only [Fintype.card_coe, Fintype.card_pi] using
    Fintype.card_congr (quadrupleInputFiberEquiv T s hs)

theorem quadrupleInputFiber_normalized_card {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k))
    (hout : ∀ z ∈ T, ∀ j, -1664 ≤ z.1 j ∧ z.1 j ≤ 1664)
    (s : Fin 4 → Fin k → ℤ) (hs : Function.Injective s) :
    (((distinctInputQuadruples T).filter (fun e ↦ (fun i ↦ (e i).val.2) = s)).card : ℝ) /
      (3329 : ℝ)^1600 = ∏ i : Fin 4, inputHitProbability hk T (s i) := by
  rw [quadrupleInputFiber_card T s hs, Nat.cast_prod]
  simp_rw [inputHitProbability_eq_fiber hk T hout]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hc : (Fintype.card Column : ℝ) = (3329 : ℝ)^400 := by
    simp [Column]
  rw [hc, ← pow_mul]

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.quadrupleInputFiber_normalized_card
