import Definitions.Def_Foundations_SubsetSumProjection
import CslibFrontier.Crypto.Computational.GoldreichLevin.Reduction
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Average-case modular subset-sum inversion at prime modulus using
Goldreich–Levin list decoding. The predictor reuses one tuple of random
coins across its parity queries. The decoder tests candidates against the
public weights and returns a preimage. -/
namespace Foundations.SubsetSumDecoder
open Cslib Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.GoldreichLevin SubsetSumProjection
open scoped BigOperators
variable {n q : ℕ} [NeZero q] {Ω : Type} [Fintype Ω]

theorem parity_dot (s r : BitString n) : parity s r=dotProduct s r := by
  let f : ℕ →+ Bool := {
    toFun := fun k => decide (k%2=1)
    map_zero' := rfl
    map_add' := by intro a b; rw [Bool.add_eq_xor]; by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb] <;> omega }
  change f (∑ i, if s i && r i then 1 else 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases r i <;> rfl

abbrev Coins (n q : ℕ) (Ω : Type) := Fin (n+1) × Bool × ZMod q × Ω
noncomputable def coins (n q : ℕ) [NeZero q] (ρ : PMF Ω) : PMF (Coins n q Ω) :=
  (uniformOfFintype (Fin (n+1))).bind fun j => (uniformOfFintype Bool).bind fun b =>
    (uniformOfFintype (ZMod q)).bind fun z => ρ.map (fun u => (j,b,z,u))

def pred (D : Ω → Instance n q → Bool) (a : Weights n q) (t : ZMod q) (c : Coins n q Ω) (r : BitString n) :=
  decode c.2.1 (D c.2.2.2 (challenge r (2*c.1.val+c.2.1.toNat) (a,t) c.2.2.1))

noncomputable def observe (ρ : PMF Ω) (D : Ω → Instance n q → Bool) (atg : Instance n q) :=
  ρ.map fun u => D u atg

theorem one_query (ρ : PMF Ω) (D : Ω → Instance n q → Bool) (a : Weights n q) (t : ZMod q) (r : BitString n) :
    (coins n q ρ).map (fun c => pred D a t c r) = predict (observe ρ D) (a,t) r := by
  simp [coins,predict,pred,observe,PMF.map_bind,PMF.map_comp,Function.comp_def]

noncomputable def accuracy (ρ : PMF Ω) (D : Ω → Instance n q → Bool) (a : Weights n q) :=
  (parityPredictionExperiment (BitString.SubsetSum.hash a) (pred D a) (fun _ => coins n q ρ) true).toReal
noncomputable def inverter (ρ : PMF Ω) (D : Ω → Instance n q → Bool) (k : ℕ) (a : Weights n q) :=
  invertSigned (BitString.SubsetSum.hash a) (pred D a) (fun _ => coins n q ρ) k
noncomputable def success (ρ : PMF Ω) (D : Ω → Instance n q → Bool) (k : ℕ) (a : Weights n q) :=
  (inversionExperiment (uniformOfFintype (BitString n)) (BitString.SubsetSum.hash a) (inverter ρ D k a) true).toReal

theorem read_bit (v : PMF Bool) (b : Bool) : ((v.map (fun h => h == b)) true).toReal=(v b).toReal := by
  cases b <;> simp [PMF.map_apply,tsum_fintype]

theorem by_query (ρ : PMF Ω) (D : Ω → Instance n q → Bool) (a : Weights n q) :
    accuracy ρ D a = 𝔼 s : BitString n, 𝔼 r : BitString n,
      ((predict (observe ρ D) (a,BitString.SubsetSum.hash a s) r) (parity s r)).toReal := by
  unfold accuracy parityPredictionExperiment
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,toReal_uniformOfFintype_bind_apply]
  apply Finset.expect_congr rfl
  intro s _
  have he : ((coins n q ρ).bind fun c => (uniformOfFintype (BitString n)).map (fun r =>
      pred D a (BitString.SubsetSum.hash a s) c r == dotProduct s r)) =
      (uniformOfFintype (BitString n)).bind fun r =>
        (predict (observe ρ D) (a,BitString.SubsetSum.hash a s) r).map (fun h => h == parity s r) := by
    simp only [←one_query,PMF.map_comp,Function.comp_def,parity_dot,PMF.map]
    rw [PMF.bind_comm]
    simp [PMF.bind_bind]
  rw [he,toReal_uniformOfFintype_bind_apply]
  simp_rw [read_bit]

noncomputable def gap (ρ : PMF Ω) (D : Ω → Instance n q → Bool) : ℝ :=
  (𝔼 s : BitString n, (((planted s).bind (observe ρ D)) true).toReal) -
    (((uniformOfFintype (Instance n q)).bind (observe ρ D)) true).toReal

theorem avg_accuracy [Fact q.Prime] (hq : 2*n+1<q) (ρ : PMF Ω) (D : Ω → Instance n q → Bool) :
    (𝔼 a : Weights n q, accuracy ρ D a) = 1/2+gap ρ D/(2*(n+1)) := by
  simp_rw [by_query]
  rw [Finset.expect_comm]
  have key (s r : BitString n) :
      (𝔼 a : Weights n q, ((predict (observe ρ D) (a,BitString.SubsetSum.hash a s) r) (parity s r)).toReal) =
      1/2 + ((((planted s).bind (observe ρ D)) true).toReal -
        (((uniformOfFintype (Instance n q)).bind (observe ρ D)) true).toReal)/(2*(n+1)) := by
    have h := parity_reduction hq s r (observe ρ D)
    simpa only [planted,PMF.bind_map,Function.comp_def,toReal_uniformOfFintype_bind_apply] using h
  calc
    _ = 𝔼 s : BitString n, 𝔼 r : BitString n, 𝔼 a : Weights n q,
        ((predict (observe ρ D) (a,BitString.SubsetSum.hash a s) r) (parity s r)).toReal := by
      apply Finset.expect_congr rfl; intro s _; rw [Finset.expect_comm]
    _ = _ := by
      simp_rw [key,Fintype.expect_const]
      rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_div,Finset.expect_sub_distrib,Fintype.expect_const]
      rfl

theorem inversion [Fact q.Prime] (hq : 2*n+1<q) (ρ : PMF Ω) (D : Ω → Instance n q → Bool)
    (δ : ℝ) (hδ : 0<δ) (k : ℕ) (hk : 0<k) (hsize : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    (|gap ρ D|/(2*(n+1))-δ)/8 ≤ 𝔼 a : Weights n q, success ρ D k a := by
  have local_bound (a : Weights n q) : |accuracy ρ D a-1/2| ≤ δ+8*success ρ D k a := by
    by_cases h : δ≤|accuracy ρ D a-1/2|
    · have hi := invertSigned_success_ge (BitString.SubsetSum.hash a) (pred D a) (fun _ => coins n q ρ)
        _ (hδ.trans_le h) hk (le_refl _) (hsize.trans (by gcongr))
      change |accuracy ρ D a-1/2|/8 ≤ success ρ D k a at hi
      linarith
    · have hpos : 0≤success ρ D k a := ENNReal.toReal_nonneg
      linarith
  have hh := (Finset.abs_expect_le Finset.univ (fun a : Weights n q => accuracy ρ D a-1/2)).trans
    (Finset.expect_le_expect (fun a _ => local_bound a))
  rw [Finset.expect_sub_distrib,Fintype.expect_const,avg_accuracy hq,add_sub_cancel_left,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ)≤2*(n+1)),Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect] at hh
  linarith
end Foundations.SubsetSumDecoder
