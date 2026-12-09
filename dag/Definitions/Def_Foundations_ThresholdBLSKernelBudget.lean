import Definitions.Def_Foundations_ThresholdBLSKernelLayout
import Definitions.Def_Foundations_GQCost

/-! Bit-width polynomial for the complete fixed-shape grouped solver input,
including zero rows, augmented right-hand sides and outer framing. -/
namespace Foundations.ThresholdBLSKernelBudget
open SigabaNeo ThresholdBLSSelection ThresholdSpanTape RSAHashWires RSAHashStages MerkleBounds
structure Widths where
  owners : ℕ
  rows : ℕ
  degree : ℕ
  bits : ℕ

def size (x : Widths) := x.owners+x.rows+x.degree+x.bits
def payload (x : Widths) := x.bits*(x.rows*(x.degree+1))
def budget (x : Widths) := 500000*(500000*(1000000000000000000*
  (x.owners+(2*x.rows+8*x.owners)+12)^3)*(1000000000000000000*
  (x.rows+x.rows*(x.bits*x.degree+x.bits+(x.bits*x.degree+x.bits)+8)+12)^3))*
  RSAHashWires.bound (payload x) (2*payload x+1)

theorem polynomial : Poly size budget := by
  have n : Poly size Widths.owners := linear (by intro x;unfold size;omega)
  have r : Poly size Widths.rows := linear (by intro x;unfold size;omega)
  have d : Poly size Widths.degree := linear (by intro x;unfold size;omega)
  have w : Poly size Widths.bits := linear (by intro x;unfold size;omega)
  have p : Poly size payload := w.mul (r.mul (d.add (MerkleBounds.const 1)))
  have tag := GQCost.wire p (((MerkleBounds.const 2).mul p).add (MerkleBounds.const 1))
  unfold budget
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem framing {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d) (w : ℕ) :
    (ThresholdBLSKernelLayout.prepare counts M w).cost≤budget ⟨n,(List.ofFn counts).sum,d,w⟩ := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (ThresholdBLSPackedKernel.cost counts M w))
  exact (routeN _ _ _).cost.trans_eq (by simp [routeN,width,ThresholdBLSKernelLayout.length,ThresholdBLSGroupReply.length_order,payload])

theorem uniform : ∃ C e : ℕ,∀ {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
    (M : Row counts → Linear q d) (w : ℕ),
    (ThresholdBLSKernelLayout.prepare counts M w).cost≤C*(n+(List.ofFn counts).sum+d+w+1)^e := by
  obtain ⟨C,e,h⟩ := polynomial
  exact ⟨C,e,fun counts M w => (framing counts M w).trans (h _)⟩

end Foundations.ThresholdBLSKernelBudget
