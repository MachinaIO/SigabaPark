import Definitions.Def_Foundations_Impl_ThresholdElGamal

open Foundations.ThresholdElGamal

theorem solution {G : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]
    (v : G) (hv : v ^ q = 1) (J : Finset ℕ) (x : ℕ → ZMod q)
    (hx : Set.InjOn x J) (f : Polynomial (ZMod q)) (hf : f.degree < J.card) :
    combine J x (share v f x) = v ^ (f.eval 0).val := by
  have h0 := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hx hf)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at h0
  let a := ∑ j ∈ J, (f.eval (x j)).val * ((Lagrange.basis J x j).eval 0).val
  have ha : (a : ZMod q) = f.eval 0 := by
    simpa [a] using h0.symm
  have hm : v ^ (a % q) = v ^ a := by
    conv_rhs => rw [← Nat.mod_add_div a q, pow_add, pow_mul, hv, one_pow, mul_one]
  simp only [combine, share, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  change v ^ a = v ^ (f.eval 0).val
  rw [← ha, ZMod.val_natCast, hm]
