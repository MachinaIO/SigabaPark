import Definitions.Def_Foundations_PKEPublicEmbedding
import Definitions.Def_Foundations_PKE_HybridResourceCertificate

/-! Boneh–Shoup Theorem 11.1. Each adjacent hybrid uses one explicit SS
adversary. The padded proof uses a rejecting decryption algorithm internally,
which lets a public machine simulate every decryption response. Source security
bits are measured on the same public game, keeping the algorithm input fixed.
For a fixed target and scheme, all sufficiently large source levels meet the gate. -/
namespace Foundations.PKE.PublicCPA
open SigabaNeo Cslib PublicEmbedding
noncomputable def mid (p : Params) (I : Impl sig) (A : Machine 1) (j : ℕ) :=
  HybridRelay.machine (HybridRelay.routines p (dummy I) (extend A) j)
noncomputable def reduction (p : Params) (I : Impl sig) (A : Machine 1) (j : ℕ) :=
  relay p I (mid p I A j)
noncomputable def gap (p : Params) (I : Impl sig) (A : Machine 1) :=
  |outputsOne (oneChannelExp p I (ssOracle p I) false false A) -
    outputsOne (oneChannelExp p I (ssOracle p I) false true A)|

theorem advantage (p : Params) (I : Impl sig) (A : Machine 1) :
    |outputsOne (oneChannelExp p I (cpaOracle p I) () false A) -
      outputsOne (oneChannelExp p I (cpaOracle p I) () true A)| ≤
      ∑ j ∈ Finset.range A.time, gap p I (reduction p I A j) := by
  rw [cpa,cpa]
  have h := advantage_le_sum p (dummy I) (extend A) (mid p I A)
    (fun j _ => HybridRelay.machine_law (HybridRelay.routines p (dummy I) (extend A) j))
  simpa only [gap,reduction,ss,show (extend A).time=A.time from rfl] using h

noncomputable def budget (K d : ℕ) (p : Params) (I : Impl sig) (N : ℕ) :=
  let H := K*(HybridRelay.schemeSize p (dummy I))^d*(9*N)^d
  RejectionCPA.factor (space p) H (I.machine Alg.enc).time * H

private theorem mono_factor (p : Cipher.Params) (E j k : ℕ) (h : j≤k) :
    RejectionCPA.factor p j E ≤ RejectionCPA.factor p k E := by
  dsimp [RejectionCPA.factor,RejectionCPA.timeCap,RejectionCPA.countBound,RejectionCPA.logCap,
    RejectionForward.work,RejectionForward.cap,MRoutine.queryTime]
  gcongr

theorem reductions_cost : ∃ K d : ℕ, ∀ (p : Params) (I : Impl sig) (A : Machine 1) (j N : ℕ),
    j<A.time → A.cost≤N → (reduction p I A j).cost ≤ budget K d p I N := by
  obtain ⟨K,d,h⟩ := HybridRelay.polyResources
  refine ⟨(HashSignS.factK 4 2 1*K^5)*(59*HashSignS.factK 2 3 HybridRelay.clockC),d*5+21,?_⟩
  intro p I A j N hj hN
  let R := HybridRelay.routines p (dummy I) (extend A) j
  have hR := h ⟨p,dummy I,extend A,j,hj⟩
  have hz : HybridRelay.resources R ≤ K*HybridRelay.schemeSize p (dummy I)^d*(extend A).cost^d := by
    simpa only [HybridRelay.size,mul_pow,← Nat.mul_assoc] using hR
  have hm := HybridRelay.cost_of_resources R hz
  have he := (extend_cost A).trans (Nat.mul_le_mul_left 9 hN)
  let H := (HashSignS.factK 4 2 1*K^5)*(59*HashSignS.factK 2 3 HybridRelay.clockC)*
    HybridRelay.schemeSize p (dummy I)^(d*5+21)*(9*N)^(d*5+21)
  have hm' : (mid p I A j).cost ≤ H := hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
  have ht := (Nat.le_add_right (mid p I A j).time (mid p I A j).descLen).trans hm'
  exact (RejectionCPA.cost_le ..).trans (Nat.mul_le_mul ((RejectionCPA.costFactor_le ..).trans (mono_factor _ _ _ _ ht)) hm')

theorem uniform : ∃ K d : ℕ, ∀ (p : Params) (I : Impl sig) (s : ℕ),
    (∀ B : Machine 1, (2:ℝ)^s * gap p I B ^ 2 ≤ B.cost) →
    (2:ℝ)^p.secBits*((2:ℝ)^p.secBits)^2*budget K d p I (2^p.secBits) ≤ 2^s →
    CPASecure p I := by
  obtain ⟨K,d,hK⟩ := reductions_cost
  refine ⟨K,d,fun p I s hs gate A => ?_⟩
  let a := outputsOne (oneChannelExp p I (cpaOracle p I) () false A)
  let b := outputsOne (oneChannelExp p I (cpaOracle p I) () true A)
  let N : ℕ := 2^p.secBits
  let B := budget K d p I N
  have hN : (N:ℝ)=2^p.secBits := by simp [N]
  change (2:ℝ)^p.secBits*(a-b)^2 ≤ A.cost
  by_cases large : N ≤ A.cost
  · have h₀ := outputsOne_mem' (oneChannelExp p I (cpaOracle p I) () false A)
    have h₁ := outputsOne_mem' (oneChannelExp p I (cpaOracle p I) () true A)
    change 0≤a ∧ a≤1 at h₀
    change 0≤b ∧ b≤1 at h₁
    have hsq : (a-b)^2≤1 := by nlinarith [mul_nonneg (show 0≤1-(a-b) by linarith) (show 0≤1+(a-b) by linarith)]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by simpa [← hN] using (show (N:ℝ) ≤ A.cost by exact_mod_cast large))
  · let f (j : ℕ) := gap p I (reduction p I A j)
    have hcost : A.cost ≤ N := by omega
    have hn : A.time ≤ N := (Nat.le_add_right A.time A.descLen).trans hcost
    have h₁ (j) (hj : j∈Finset.range A.time) : f j ^ 2 ≤ (B:ℝ)/2^s := by
      apply (le_div_iff₀ (by positivity)).2
      rw [mul_comm]
      exact (hs _).trans (by exact_mod_cast hK p I A j N (Finset.mem_range.mp hj) hcost)
    have hsum := Finset.sum_le_sum h₁
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range A.time) (f := f)
    rw [Finset.card_range] at hcs
    have hgap : |a-b| ≤ ∑ j ∈ Finset.range A.time, f j := advantage p I A
    have hsq : (a-b)^2 ≤ (∑ j ∈ Finset.range A.time, f j)^2 := by
      rw [← sq_abs (a-b)]
      exact pow_le_pow_left₀ (abs_nonneg _) hgap _
    have ht : (A.time:ℝ) ≤ 2^p.secBits := hN ▸ (by exact_mod_cast hn : (A.time:ℝ)≤N)
    have he : (a-b)^2 ≤ ((2:ℝ)^p.secBits)^2*((B:ℝ)/2^s) := by
      apply (hsq.trans hcs).trans
      apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
      rw [← mul_assoc,← sq]
      gcongr
    have bound := mul_le_mul_of_nonneg_left he (show 0≤(2:ℝ)^p.secBits by positivity)
    have gate' : (2:ℝ)^p.secBits * (((2:ℝ)^p.secBits)^2*(B/2^s)) ≤ 1 := by
      rw [← mul_div_assoc,← mul_div_assoc,div_le_one (by positivity)]
      simpa [B,N,mul_assoc] using gate
    exact (bound.trans gate').trans (by exact_mod_cast A.one_le_cost)

end Foundations.PKE.PublicCPA
