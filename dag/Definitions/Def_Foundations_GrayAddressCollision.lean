import Definitions.Def_Foundations_GrayParallelMAC
import Definitions.Def_Foundations_HashComposeSecurity

/-! The reflected Gray coefficients do not repeat at positions below 2ⁿ.
At distinct positions an equality of masked addresses fixes the field seed.
-/
namespace Foundations.GrayAddressCollision
open SigabaNeo Cslib PrefixCBCExpansion GrayParallelMAC
theorem gray_injective (n : ℕ) : Function.Injective (fun x : Fin (2^n) => gray n x.val) := by
  intro x y eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  have bits (t b : ℕ) (ht : n-b=t) : x.val.testBit b=y.val.testBit b := by
    induction t generalizing b with
    | zero =>
      have h : n≤b := by omega
      have hp : 2^n≤2^b := Nat.pow_le_pow_right (by decide) h
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hp),Nat.testBit_lt_two_pow (y.isLt.trans_le hp)]
    | succ t ih =>
      have hb : b<n := by omega
      let u : Fin n := ⟨n-1-b,by omega⟩
      have h := congrFun eq u
      simp only [gray,show n-1-u.val=b from by dsimp [u];omega,Nat.testBit_xor,Nat.testBit_div_two,
        ih (b+1) (by omega)] at h
      exact Bool.xor_left_inj.mp h
  exact bits _ _ rfl
def address {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (s : Block n)
    (x : Fin (2^n) × Block n) := x.2 + scale e (e (gray n x.1.val)) s
theorem pair {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K)
    (x y : Fin (2^n) × Block n) (hne : x≠y) :
    prob (Probability.PMF.uniformOfFintype (Block n)) (fun s => address e s x=address e s y) ≤ 1/(2:ℝ)^n := by
  classical
  let U := Probability.PMF.uniformOfFintype (Block n)
  let a := e (gray n x.1.val)
  let b := e (gray n y.1.val)
  let s₀ := e.symm ((e y.2-e x.2)/(a-b))
  have unique (s : Block n) (h : address e s x=address e s y) : s=s₀ := by
    by_cases pos : x.1=y.1
    · have same : x.2=y.2 := add_right_cancel (by simpa only [address,pos] using h)
      exact (hne (Prod.ext pos same)).elim
    · have ne : a≠b := fun h => pos (gray_injective n (e.injective h))
      have eq := congrArg e h
      simp only [address,map_add,scale,AddEquiv.apply_symm_apply] at eq
      apply e.injective
      rw [show e s₀=(e y.2-e x.2)/(a-b) from e.apply_symm_apply _]
      apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
      dsimp [a,b];linear_combination eq
  unfold prob
  apply le_trans (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top U {s₀})
    (U.toOuterMeasure.mono (show {s | address e s x=address e s y} ⊆ {s₀} from unique)))
  rw [PMF.toOuterMeasure_apply_singleton]
  simp [U,Probability.PMF.uniformOfFintype_apply,one_div,BitString.card]
theorem batch {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (S : Finset (Fin (2^n) × Block n)) :
    prob (Probability.PMF.uniformOfFintype (Block n)) (fun s => ¬ Set.InjOn (address e s) (S : Set _)) ≤
      (S.card.choose 2 : ℝ)/2^n := by
  simpa only [mul_one_div] using HashComposeSecurity.collision _ (address e) _ (pair e) S
end Foundations.GrayAddressCollision
