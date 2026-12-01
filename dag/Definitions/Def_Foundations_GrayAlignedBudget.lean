import Definitions.Def_Foundations_GrayAlignedMode

/-! Any prefix length is allowed when the inverse-field coefficient is in the
upper half of the reflected Gray order, as in the usual polynomial basis. -/
namespace Foundations.GrayAlignedBudget
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion GrayChecksumGame GrayAlignedMode
theorem count (L : ℕ) : 2*L≤(L+2).choose 2 := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [show L+1+2=(L+2)+1 by omega,Nat.choose_succ_succ' (L+2) 1,Nat.choose_one_right]
    norm_num only [Nat.reduceAdd] at *
    omega
theorem upper {n : ℕ} (hn : 0<n) (i : Fin (2^n)) (lead : GrayParallelMAC.gray n i.val ⟨0,hn⟩=true) :
    2^n≤2*i.val := by
  have eq : n-1+1=n := by omega
  have htop : i.val.testBit n=false := Nat.testBit_lt_two_pow i.isLt
  simp only [GrayParallelMAC.gray,Nat.sub_zero,Nat.testBit_xor,Nat.testBit_div_two,eq,htop] at lead
  have ge : 2^(n-1) ≤ i.val := by
    by_contra! lt
    rw [Nat.testBit_lt_two_pow lt] at lead
    contradiction
  calc 2^n = 2*2^(n-1) := by
         conv_lhs => rw [←eq,pow_succ]
         exact Nat.mul_comm ..
       _ ≤ _ := Nat.mul_le_mul_left _ ge
private theorem unitBound {α : Type} (P : PMF α) (E : α → Prop) : prob P E≤1 := by
  have h : P.toOuterMeasure {a | E a}≤1 := (P.toOuterMeasure_mono (t:=Set.univ) (Set.subset_univ _)).trans
    (le_of_eq ((P.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)))
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h) ENNReal.one_ne_top).2 h |>.trans_eq ENNReal.toReal_one
theorem all_lengths {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (last : Fin (2^n)) (high : 2^n≤2*last.val) (mask : e (GrayParallelMAC.gray n last.val)=X⁻¹)
    (F : PMF (Block n → Block n)) (a : Tree (Message n L) (Block n)) (Q : ℕ)
    (cap : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Message n L → Block n)
    let win := fun (D : PMF (Block n → Block n)) => prob D (fun g => (transcript g (test e X a)).1=true)
    (∀ g,(transcript g (test e X a)).2.length≤(L+1)*Q+1) ∧
    |prob F (fun g => (transcript (aligned e X g) a).1=true)-prob V (fun f => (transcript f a).1=true)| ≤
      |win F-win U|+((((L+1)*Q+1).choose 2 : ℝ)+(Q.choose 2:ℝ))/2^n := by
  intro U V win
  by_cases hl : L<last.val
  · exact reduction e X last hl mask F a Q cap
  refine ⟨fun g => (calls e X a g).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cap _)) _),?_⟩
  by_cases q : Q=0
  · subst Q
    cases a with
    | pure b =>
      have same : prob F (fun _ => b=true)=prob V (fun _ => b=true) := by
        cases b with
        | false => simp [prob]
        | true =>
          simp only [prob,eq_self,Set.setOf_true]
          rw [(F.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _),(V.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)]
      change |prob F (fun _ => b=true)-prob V (fun _ => b=true)|≤_
      rw [same,sub_self,abs_zero]
      positivity
    | liftBind m k =>
      have h := cap (fun _ => 0)
      change (_::_).length≤0 at h
      simp at h
  · have hsize : L+2≤(L+1)*Q+1 := by
      have h : (L+1)*1≤(L+1)*Q := Nat.mul_le_mul_left _ (by omega)
      omega
    have nat : 2^n≤((L+1)*Q+1).choose 2 := high.trans
      ((Nat.mul_le_mul_left 2 (by omega : last.val≤L)).trans ((count L).trans (Nat.choose_le_choose 2 hsize)))
    have real : (2:ℝ)^n≤(((L+1)*Q+1).choose 2:ℝ) := by exact_mod_cast nat
    have big : (1:ℝ)≤((((L+1)*Q+1).choose 2:ℝ)+(Q.choose 2:ℝ))/2^n :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (Q.choose 2)])
    have gap (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (a : u≤1) (b : v≤1) : |u-v|≤1 := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    exact (gap _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (unitBound _ _) (unitBound _ _)).trans
      (big.trans (le_add_of_nonneg_left (abs_nonneg _)))
end Foundations.GrayAlignedBudget
