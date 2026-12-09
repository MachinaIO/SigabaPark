import Definitions.Def_Foundations_Impl_GenericThresholdSig_ForgeryExtraction

/-! # The server-index loss in threshold signature security

For every adaptive threshold adversary its actual forgery probability is
bounded by a sum of N honest-component events. A simulator for a fixed index
must win the ordinary signature game with at least that event's probability.
-/
namespace Foundations.GenericThresholdSig.SecurityTrace
open SigabaNeo
open scoped ENNReal

theorem sum_bound (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (A : Machine 2) :
    prob (ThresholdSig.forgeExp p I A) (ThresholdSig.Wins p) ≤
      ∑ j ∈ Finset.Icc 1 p.n, prob (experiment p I A) (good p b S B j) := by
  classical
  let μ := experiment p I A
  let F := Finset.Icc 1 p.n
  let W := {r : Observed | ThresholdSig.Wins p r.1}
  let G := fun j => {r : Observed | good p b S B j r}
  have h : μ.toOuterMeasure W ≤ ∑ j ∈ F, μ.toOuterMeasure (G j) := by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun r => ?_
    by_cases hw : r ∈ W
    · by_cases hr : r ∈ μ.support
      · obtain ⟨j,hj,hg⟩ := win_has_index p b S I B law A r hr hw
        rw [Set.indicator_of_mem hw]
        apply le_trans _ (Finset.single_le_sum (f:=fun j => (G j).indicator μ r) (fun _ _ => zero_le) hj)
        exact le_of_eq (Set.indicator_of_mem (show r ∈ G j from hg) _).symm
      · exact (Set.indicator_le_self ..).trans (le_trans (le_of_eq ((PMF.apply_eq_zero_iff ..).mpr hr)) zero_le)
    · rw [Set.indicator_of_notMem hw]; exact zero_le
  have fin (j : ℕ) : μ.toOuterMeasure (G j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one ..)
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => fin j)) h
  rw [ENNReal.toReal_sum (fun j _ => fin j)] at h'
  rw [prob,marginal,PMF.toOuterMeasure_map_apply]
  exact h'

def simulationSize (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  p.n + (ThresholdSig.paramsWord p).length + (Signature.paramsWord b).length + Signature.cost S + 1

def Simulates (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (A : Machine 2) (j : ℕ) (R : Machine 1) : Prop :=
  prob (experiment p I A) (good p b S B j) ≤ prob (Signature.forgeExp b S none R) (Signature.Wins b)

/-- Concrete transfer for a uniform family of fixed-index simulators. Above
the security threshold the cost of the original adversary alone suffices. -/
theorem secure_of_simulators (K d : ℕ) (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B)
    (hsim : ∀ (A : Machine 2) (j : ℕ), j ∈ Finset.Icc 1 p.n → ∃ R : Machine 1,
      Simulates p b S I B A j R ∧ R.cost ≤ K*(simulationSize p b S + A.cost)^d)
    (hbase : Signature.Secure b S)
    (margin : 2^p.secBits * p.n * K * (simulationSize p b S + 2^p.secBits)^d ≤ 2^b.secBits) :
    ThresholdSig.Secure p I := by
  intro A
  let W := prob (ThresholdSig.forgeExp p I A) (ThresholdSig.Wins p)
  let limit := K*(simulationSize p b S + 2^p.secBits)^d
  change (2 : ℝ)^p.secBits * W ≤ A.cost
  by_cases ht : 2^p.secBits ≤ A.cost
  · have hw : W ≤ 1 := by
      unfold W prob; exact_mod_cast ENNReal.toReal_mono ENNReal.one_ne_top (ElGamal.outer_le_one ..)
    exact (mul_le_of_le_one_right (by positivity) hw).trans (by exact_mod_cast ht)
  · have ho (j : ℕ) (hj : j ∈ Finset.Icc 1 p.n) :
        (2 : ℝ)^b.secBits * prob (experiment p I A) (good p b S B j) ≤ limit := by
      obtain ⟨R,hr,hcost⟩ := hsim A j hj
      have hc : R.cost ≤ limit := hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      exact ((mul_le_mul_of_nonneg_left hr (by positivity)).trans (hbase R)).trans (by exact_mod_cast hc)
    have hh := mul_le_mul_of_nonneg_left (sum_bound _ _ _ _ _ law A) (by positivity : 0 ≤ (2 : ℝ)^b.secBits)
    rw [Finset.mul_sum] at hh
    have hsum := (Finset.sum_le_sum ho)
    have hcard : (Finset.Icc 1 p.n).card = p.n := by simp
    simp only [Finset.sum_const,hcard,nsmul_eq_mul] at hsum
    have e : (2 : ℝ)^b.secBits * W ≤ p.n * (limit : ℝ) := hh.trans hsum
    have hm : (2 : ℝ)^p.secBits*(p.n*(limit : ℝ)) ≤ (2 : ℝ)^b.secBits := by
      dsimp [limit]; push_cast; exact_mod_cast (by simpa [Nat.mul_assoc] using margin :
        2^p.secBits*(p.n*(K*(simulationSize p b S+2^p.secBits)^d)) ≤ 2^b.secBits)
    have h : (2 : ℝ)^b.secBits * ((2 : ℝ)^p.secBits*W) ≤ (2 : ℝ)^b.secBits * 1 := by
      calc
        _ = (2 : ℝ)^p.secBits * ((2 : ℝ)^b.secBits*W) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left e (by positivity)).trans (by simpa using hm)
    have positive : 0 < (2 : ℝ)^b.secBits := by positivity
    apply ((le_of_mul_le_mul_left h positive)).trans
    exact_mod_cast A.one_le_cost

end Foundations.GenericThresholdSig.SecurityTrace
