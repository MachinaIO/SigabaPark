import Definitions.Def_Foundations_ThresholdPowerProductCost

/-! Concrete interpolation in the multiplicative group of units of Z/pZ.
This is the group operation used by both threshold ElGamal combination and
the public share commitments in its CPA simulator. -/
namespace Foundations.ThresholdElGamalInterpolationTape
open SigabaNeo Cslib SigabaNeo.Lattices.Algo ThresholdPowerProductTape ThresholdElGamalFull
variable {p q m : ℕ} [NeZero p] [Fact q.Prime] {I : Type} [Fintype I] [DecidableEq I]

def bases (m : ℕ) (v : Fin m → (ZMod p)ˣ) := List.ofFn (fun j => (v j : ZMod p))
def powers (w m : ℕ) (f : Fin m → ZMod q) := List.ofFn (fun j => toBits w (f j).val)

theorem product_ofFn {w : ℕ} (hw : q≤2^w) (f : Fin m → ZMod q) (v : Fin m → (ZMod p)ˣ) :
    product (powers w m f) (bases m v) = ((∏ j, (v j)^(f j).val : (ZMod p)ˣ) : ZMod p) := by
  induction m with
  | zero => simp [product,powers,bases]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [powers,bases,List.ofFn_succ,product,Units.val_mul,Units.val_pow_eq_pow_val]
    rw [ModArith.toBits_lt_val ((f 0).val_lt.trans_le hw)]
    exact congrArg ((v 0 : ZMod p)^(f 0).val * ·) (ih (fun j => f j.succ) (fun j => v j.succ))

noncomputable def coefficients (e : Fin m ≃ I) (x : I → ZMod q) (y : ZMod q) :=
  fun j => (Lagrange.basis Finset.univ x (e j)).eval y

noncomputable def interpolate (p w b : ℕ) (e : Fin m ≃ I) (x : I → ZMod q) (y : ZMod q) :=
  machine w p (powers b m (coefficients e x y))

theorem law {w b : ℕ} (hp : 1<p) (hw : 2*p≤2^w) (hb : q≤2^b)
    (e : Fin m ≃ I) (x : I → ZMod q) (y : ZMod q) (v : I → (ZMod p)ˣ) :
    (interpolate p w b e x y).run (words w (bases m (v ∘ e))) =
      PMF.pure (toBits w ((interpolateGroup x y v : (ZMod p)ˣ) : ZMod p).val) := by
  unfold interpolate
  rw [ThresholdPowerProductTape.law hp hw _ _ (by simp [powers,bases]),product_ofFn hb]
  have eq := e.prod_comp (fun j => v j^((Lagrange.basis Finset.univ x j).eval y).val)
  exact congrArg (fun z : (ZMod p)ˣ => PMF.pure (toBits w (z : ZMod p).val)) eq

theorem cost (p w b : ℕ) (e : Fin m ≃ I) (x : I → ZMod q) (y : ZMod q) :
    (interpolate p w b e x y).cost ≤
      100000000000000000000000000*(m*w + (2*w+3+(m*(2*w+b+5)+1))+10)^5 := by
  have h (k : ℕ) (f : Fin k → ZMod q) : count w (powers b k f)=k*(2*w+b+5)+1 := by
    induction k with
    | zero => simp [powers,count]
    | succ k ih =>
      simp only [powers,List.ofFn_succ,count,length_toBits]
      change _+count w (powers b k (fun j => f j.succ))=_
      rw [ih]; ring
  let f := coefficients e x y
  have hc := ThresholdPowerProductTape.cost w p (powers b m f)
  have hl : (powers b m f).length=m := List.length_ofFn
  rw [hl,work,h] at hc
  exact hc

end Foundations.ThresholdElGamalInterpolationTape
