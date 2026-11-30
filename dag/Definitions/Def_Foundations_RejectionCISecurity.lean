import Definitions.Def_Foundations_RejectionCICost

/-! Theorem 9.1, pp. 363–365, equation (9.3). Pick a maximizer among the
explicit, fixed-index, fixed-branch CI wrappers. This only chooses the
parameters of a specified machine. The family also covers Qd = 0. -/
namespace Foundations.RejectionCISecurity
open SigabaNeo Cslib RejectionGuess

noncomputable def ci (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2)
    (b : Bool) (j : ℕ) : ℝ :=
  prob (AE.ciExp p impl (RejectionCIMachine.machine p one b (impl.machine AE.Alg.enc).time A j))
    (fun w => w = true)

noncomputable def cpa (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2)
    (b : Bool) : ℝ :=
  outputsOne (CPACipher.cpaExp p (AE.enc p impl) b
    (RejectionCPA.machine p one (impl.machine AE.Alg.enc).time A))

theorem equation (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (n : ℕ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) n) :
    ∃ b j, j < max n 1 ∧
      |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
        |cpa p impl one A false - cpa p impl one A true| + 2*n*ci p impl one A b j := by
  let E := (Finset.univ : Finset Bool) ×ˢ Finset.range (max n 1)
  have hE : E.Nonempty := ⟨(false,0),by simp [E]⟩
  obtain ⟨⟨b,j⟩,hj,hmax⟩ := Finset.exists_max_image E (fun a => ci p impl one A a.1 a.2) hE
  refine ⟨b,j,(Finset.mem_range.mp (Finset.mem_product.mp hj).2),?_⟩
  have branch (bit : Bool) :
      prob (AuthenticatedRejection.game p impl one bit true A) (fun r => r.2.2 = true) ≤ n*ci p impl one A b j := by
    calc _ ≤ _ := sum_bound p impl one bit A n hQ
         _ ≤ ∑ _i ∈ Finset.range n, ci p impl one A b j := by
           apply Finset.sum_le_sum
           intro i hi
           apply (RejectionCIMachine.success p impl one bit A i).trans
           exact hmax (bit,i) (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
             ((Finset.mem_range.mp hi).trans_le (Nat.le_max_left ..))⟩)
         _ = _ := by simp
  unfold cpa
  rw [RejectionCPA.probability,RejectionCPA.probability]
  have h₀ := abs_le.mp (AuthenticatedRejection.hop p impl one false A)
  have h₁ := abs_le.mp (AuthenticatedRejection.hop p impl one true A)
  have ha := abs_le.mp (le_refl |outputsOne (AuthenticatedRejection.game p impl one false true A) -
    outputsOne (AuthenticatedRejection.game p impl one true true A)|)
  rw [abs_le]; constructor <;> linarith [branch false,branch true]

theorem bits (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (n : ℕ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) n)
    (hp : AE.CPASecure p impl) (hi : AE.CISecure p impl) :
    let Te := (impl.machine AE.Alg.enc).time
    ∃ j < max n 1, |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      Real.sqrt ((RejectionCPA.factor p A.time Te * A.cost : ℕ) / (2:ℝ)^p.secBits) +
      2*n*((RejectionCICost.factor p one Te A j * A.cost : ℕ) / (2:ℝ)^p.secBits) := by
  dsimp only
  let Te := (impl.machine AE.Alg.enc).time
  obtain ⟨b,j,hj,h⟩ := equation p impl one A n hQ
  refine ⟨j,hj,h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  · let C := RejectionCPA.machine p one Te A
    have hc := (RejectionCPA.cost_le p one Te A).trans
      (Nat.mul_le_mul_right _ (RejectionCPA.costFactor_le p one A.time Te))
    have hcap : (C.cost : ℝ) ≤ (RejectionCPA.factor p A.time Te * A.cost : ℕ) := by exact_mod_cast hc
    have hh := hp C
    change (2:ℝ)^p.secBits * (cpa p impl one A false - cpa p impl one A true)^2 ≤ C.cost at hh
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hh.trans hcap
  · let C := RejectionCIMachine.machine p one b Te A j
    have hc := RejectionCICost.cost p one b Te A j
    have hcap : (C.cost : ℝ) ≤ (RejectionCICost.factor p one Te A j * A.cost : ℕ) := by exact_mod_cast hc
    have hh := hi C
    change (2:ℝ)^p.secBits * ci p impl one A b j ≤ C.cost at hh
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hh.trans hcap

end Foundations.RejectionCISecurity
