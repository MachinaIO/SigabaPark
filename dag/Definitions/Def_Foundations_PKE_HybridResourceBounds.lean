import Definitions.Def_Foundations_PKE_HybridEncPrep

/-! # Uniform polynomial accounting for the common hybrid layout

A bound on functions of the entire instance has one coefficient and one
exponent for all instances. The independent variable is the product of the
scheme size and adversary cost, so the same exponent can bound both factors.
-/

namespace Foundations.PKE.HybridRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM EtMR

structure Instance where
  p : Params
  impl : Impl sig
  A : Machine 2
  j : ℕ
  hj : j < A.time

def size (x : Instance) := schemeSize x.p x.impl * x.A.cost

theorem size_pos (x : Instance) : 1 ≤ size x := by
  have h : 1 ≤ schemeSize x.p x.impl := by unfold schemeSize; omega
  simpa [size] using Nat.mul_le_mul h x.A.one_le_cost

def Poly (f : Instance → ℕ) : Prop := ∃ K d : ℕ, ∀ x, f x ≤ K * size x ^ d

theorem polyConst (a : ℕ) : Poly (fun _ => a) := ⟨a,0,fun x => by simp⟩
theorem polyId : Poly size := ⟨1,1,fun x => by simp⟩
theorem Poly.below {f g : Instance → ℕ} (h : Poly g) (hf : ∀ x, f x ≤ g x) : Poly f := by
  obtain ⟨K,d,h⟩ := h; exact ⟨K,d,fun x => (hf x).trans (h x)⟩

theorem Poly.add {f g : Instance → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨K,d,hf⟩ := hf; obtain ⟨J,e,hg⟩ := hg
  refine ⟨K+J,d+e,fun x => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (size_pos _) (by omega))))
    ((hg x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (size_pos _) (by omega))))

theorem Poly.mul {f g : Instance → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨K,d,hf⟩ := hf; obtain ⟨J,e,hg⟩ := hg
  refine ⟨K*J,d+e,fun x => (Nat.mul_le_mul (hf x) (hg x)).trans_eq ?_⟩
  rw [pow_add]; ring

theorem Poly.pow {f : Instance → ℕ} (hf : Poly f) (e : ℕ) : Poly (fun x => f x ^ e) := by
  obtain ⟨K,d,hf⟩ := hf
  exact ⟨K^e,d*e,fun x => (Nat.pow_le_pow_left (hf x) e).trans_eq (by rw [mul_pow,pow_mul])⟩

def lensLen (x : Instance) := (encFinset x.p.msgLens).length
def sysCost (x : Instance) := cost x.impl
noncomputable def W (x : Instance) := fieldCap x.p x.impl x.A x.j
noncomputable def M (x : Instance) := localEnc x.impl
def n (x : Instance) := x.A.time
def lim (x : Instance) := sysCost x + 1
def L (x : Instance) := viewCap x.p x.impl - 1

theorem polyScheme : Poly (fun x => schemeSize x.p x.impl) :=
  polyId.below fun x => Nat.le_mul_of_pos_right _ x.A.one_le_cost

theorem polyA : Poly (fun x => x.A.cost) :=
  polyId.below fun x => Nat.le_mul_of_pos_left _ (by unfold schemeSize; omega)

theorem polyN : Poly n := polyA.below (by intro x; unfold n Machine.cost; omega)
theorem polyJ : Poly Instance.j := polyN.below fun x => x.hj.le
theorem polyCost : Poly sysCost := polyScheme.below (by intro x; unfold sysCost schemeSize; omega)
theorem polyLens : Poly lensLen := polyScheme.below (by intro x; unfold lensLen schemeSize; omega)
theorem polyLim : Poly lim := Poly.add polyCost (polyConst 1)

theorem polyPw : Poly (fun x => (paramsWord x.p).length) :=
  (Poly.mul (polyConst 4) polyScheme).below (by
    intro x; simp [paramsWord,ElGamalR.length_encodeTuple,unary,schemeSize]; omega)

theorem polyView : Poly (fun x => viewCap x.p x.impl) := by
  have hk : Poly (fun x => (x.impl.machine Alg.keyGen).time) :=
    polyCost.below (by intro x; unfold sysCost cost; omega)
  unfold viewCap
  exact Poly.add (Poly.add (Poly.mul (polyConst 2) polyPw) (Poly.mul (polyConst 2) hk)) (polyConst 2)

theorem polyL : Poly L := polyView.below (by intro x; unfold L; omega)

theorem polyDriver : Poly (fun x => (driver x.p x.impl x.A).time) := by
  let K := 59 * HashSignS.factK 2 3 clockC
  apply (Poly.mul (Poly.mul (Poly.mul (polyConst K) (Poly.pow polyScheme 21)) (Poly.pow polyA 20)) polyA).below
  intro x
  have h := InSubmit.cost_submit_le (HashSignS.clk x.A x.A.time (cost x.impl + 1)) (viewCap x.p x.impl)
  have hc := HashSignS.cost_clk_le x.A x.A.time (cost x.impl + 1)
  have hu : (driver x.p x.impl x.A).cost ≤ _ := h.trans (Nat.mul_le_mul_left _ hc)
  rw [← Nat.mul_assoc] at hu
  exact (Nat.le_add_right _ _).trans (hu.trans (Nat.mul_le_mul_right _ (driver_factor x.p x.impl x.A)))

theorem polyW : Poly W := by
  unfold W fieldCap
  exact Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add polyDriver polyView) polyJ)
    (polyConst 2)) (Poly.mul (Poly.add polyN (polyConst 1))
      (Poly.add (Poly.mul (polyConst 2) polyLim) (polyConst 1)))) polyLens) (polyConst 1)

theorem polyMachine : Poly (fun x => (M x).cost) :=
  (Poly.mul (Poly.mul (polyConst 500000) polyCost) (Poly.mul (polyConst GGMHM.KM)
    (Poly.pow (Poly.mul (polyConst 16) polyLim) 2))).below fun x => localEnc_cost x.impl

theorem polyTapes : Poly (fun x => 3 ^ (42 + mTapes (M x))) := by
  apply (Poly.mul (polyConst (3^45)) (Poly.pow polyMachine 2)).below
  intro x
  have ht := ElGamalE.three_pow_tapes_le (M x)
  have he : 42 + mTapes (M x) = 45 + (M x).tapes * 2 := by unfold mTapes; omega
  rw [he,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)

theorem polyTable : Poly (fun x => lookCount (ElGamalE.tblL x.p.msgLens) []) := by
  apply (Poly.add (Poly.mul polyLens (Poly.add polyLens (polyConst 5))) (polyConst 1)).below
  intro x
  apply (ElGamalE.lookCount_tblL x.p.msgLens (lensLen x) (fun _ h => le_length_encFinset h)).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (ElGamalE.card_le_Lm x.p)) _

end Foundations.PKE.HybridRelay
