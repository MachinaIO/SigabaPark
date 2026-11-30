import Definitions.Def_Foundations_SigmaReplayPrices

/-! # Coupling the global replay clock to the selected sessions
Theorem 19.24 of Boneh–Shoup. Session selections may be correlated. Each
marginal consists of a prefix, a selection probability, and the distribution
of the selected job. The same global tape machine processes their dense list. -/
namespace Foundations.SigmaSessionCoupling
open SigabaNeo Cslib SigmaShares SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff SigmaReplayPrices
open scoped ENNReal
noncomputable def price (K N : ℕ) (g : ℝ) := if g≤2/(N:ℝ) then (K:ℝ) else 2/g

theorem prices (K N : ℕ) (hk : K≤N) (hn : 0<N) (g p : ℝ) (g0 : 0≤g)
    (hit : g-1/(N:ℝ)≤p) :
    0≤price K N g ∧ g*price K N g≤2 ∧ ((K:ℝ)≤price K N g ∨ 1≤p*price K N g) := by
  have npos : (0:ℝ)<N := by exact_mod_cast hn
  unfold price
  split_ifs with small
  · refine ⟨by positivity,?_,Or.inl le_rfl⟩
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (K:ℝ)≤N) g0).trans ((le_div_iff₀ npos).mp small)
  · have gp : 0<g := lt_trans (by positivity : (0:ℝ)<2/N) (lt_of_not_ge small)
    refine ⟨by positivity,?_,Or.inr ?_⟩
    · field_simp <;> norm_num
    · rw [←mul_div_assoc,le_div_iff₀ gp];simp only [div_eq_mul_inv,one_mul] at small hit;linarith

def slots {B : ℕ} (x : Fin B → Option Wd) := (List.ofFn x).flatMap Option.toList
def charge (c : Wd → ℝ≥0∞) (o : Option Wd) := o.elim 0 c
theorem add_slots {B : ℕ} (c : Wd → ℝ≥0∞) (x : Fin B → Option Wd) :
    credit c (slots x)=∑ i,charge c (x i) := by
  have aux (l : List (Option Wd)) : credit c (l.flatMap Option.toList)=(l.map (charge c)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simp_all [credit,charge]
  rw [slots,aux,List.map_ofFn,List.sum_ofFn];rfl

theorem mean_sum {S : Type} {B : ℕ} (D : PMF S) (f : Fin B → S → ℝ≥0∞) :
    mean D (fun s => ∑ i,f i s)=∑ i,mean D (f i) := by
  simp only [mean,Finset.mul_sum,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

theorem marginal {S : Type} (D : PMF S) (sel : S → Option Wd) (c : Wd → ℝ≥0∞)
    (proposal : PMF Wd) (g : Wd → ℝ≥0∞)
    (mass : ∀ w,(D.map sel) (some w)≤proposal w*g w)
    (localCost : ∀ w,g w*c w≤2) :
    mean D (fun s => charge c (sel s))≤2 := by
  have eq : mean D (fun s => charge c (sel s))=mean (D.map sel) (charge c) := by
    simp only [mean,Probability.PMF.tsum_map_mul]
  rw [eq,mean,←(Equiv.optionEquivSumPUnit.{0,0} Wd).symm.tsum_eq,ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,tsum_zero,charge,Option.elim_none,mul_zero,add_zero]
  simp only [charge,Option.elim_none,mul_zero,zero_add,Option.elim_some]
  calc _ ≤ ∑' w,proposal w*2 := by
          apply tsum_le_tsum;intro w
          exact ((mul_le_mul_left (mass w) _).trans (by rw [mul_assoc];exact mul_le_mul_right (localCost w) _))
       _ = 2 := mean_const proposal 2

theorem coupled {S : Type} (B j a K : ℕ) (R : Machine) (positive : 0<B)
    (trial : Wd → PMF (Bool × Wd)) (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (D : PMF S)
    (selected : S → Fin B → Option Wd) (initial : S → State)
    (fits : ∀ s∈D.support,Fits B j a (initial s))
    (data : ∀ s∈D.support,Holds j (initial s).flags (initial s).jobs (slots (selected s)))
    (c : Wd → ℝ≥0∞) (pay : ∀ w,(K:ℝ≥0∞)≤c w ∨ 1≤(trial w).map Prod.fst true*c w)
    (proposal : Fin B → PMF Wd) (g : Fin B → Wd → ℝ≥0∞)
    (mass : ∀ i w,(D.map (fun s => selected s i)) (some w)≤proposal i w*g i w)
    (localCost : ∀ i w,g i w*c w≤2) :
    K*mean (D.bind (fun s => (machine B j a K R).run (framed (initial s))))
      (fun w => busy (decode (encodeTuple [w]))) ≤ 2*B := by
  rw [mean_bind,←mean_scale]
  calc _ ≤ mean D (fun s => credit c (slots (selected s))) := by
          apply mean_mono
          intro s hs
          rw [law B j a K R positive trial run width _ (fits s hs)]
          simp only [mean,Probability.PMF.tsum_map_mul]
          change K*mean (iterate _ K (initial s)) (fun t => busy (decode (framed t)))≤_
          simp only [decode_framed]
          have l : (slots (selected s)).length≤B := by
            unfold slots
            rw [List.length_flatMap]
            calc _ ≤ ((List.ofFn (selected s)).map (fun _ => 1)).sum := by
                        apply List.sum_le_sum;intro o ho;cases o <;> simp
                 _ = B := by simp [List.sum_ofFn,Function.comp_def]
          exact SigmaReplayPrices.terminal K j a trial c pay K le_rfl _ _ (data s hs)
            (by rw [(fits s hs).2.1,Nat.mul_comm B];exact Nat.mul_le_mul_left _ l)
            (by rwa [(fits s hs).1])
       _ = ∑ i,mean D (fun s => charge c (selected s i)) := by simp only [add_slots,mean_sum]
       _ ≤ ∑ _i : Fin B,(2:ℝ≥0∞) := Finset.sum_le_sum (fun i _ => marginal D _ c (proposal i) (g i) (mass i) (localCost i))
       _ = _ := by simp [mul_comm]
end Foundations.SigmaSessionCoupling
