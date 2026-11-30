import Definitions.Def_Foundations_HashStopping
/-! Boneh–Shoup Theorem 18.5, p. 738. To use its stated assumption at levels 1 through n, initialize the public key to H iterated n times and send H iterated n-1 through 0 times. The final token is the seed. The n=0 experiment has no attempts. -/
namespace Foundations.ChainIndex
open SigabaNeo HashHistory

def key (H : Word → Word) (n : ℕ) (seed : Word) := H^[n] seed
def token (H : Word → Word) (n q : ℕ) (seed : Word) := H^[n-(q+1)] seed
theorem accepts (H : Word → Word) (n q : ℕ) (seed : Word) (hq : q<n) :
    H (token H n q seed) = key H (n-q) seed := by
  unfold token key
  rw [show n-q=n-(q+1)+1 by omega,Function.iterate_succ_apply']
noncomputable def inversion (H : Word → Word) (w j : ℕ) :=
  (uniformWord w).map fun k => (key H j k,HashStopping.good w H (key H j k))
noncomputable def experiment (A : Machine) (H : Word → Word) (w n : ℕ) :=
  ((uniformWord w).bind fun k => HashStopping.play A w (n-1) H k (List.range n)) true

theorem secure (M A : Machine) (H : Word → Word) (w n bits kbits : ℕ)
    (len : ∀ x : Word, x.length=w → (H x).length=w)
    (law : ∀ x : Word, x.length=w → M.run x=PMF.pure (H x))
    (hard : ∀ j, 1≤j → j≤n → ∀ B : Machine, WinBits kbits B.cost (B.solveProb (inversion H w j)))
    (budget : (2:ℝ)^bits*(∑ q ∈ Finset.range n, HashStopping.factor M w q : ℕ) ≤ 2^kbits) :
    WinBits bits A.cost (experiment A H w n).toReal := by
  classical
  cases n with
  | zero => simp [experiment,HashStopping.play,PMF.pure_apply,WinBits]
  | succ l =>
    let f (q : ℕ) := HashStopping.avg w (HashStopping.trial A H w l q)
    have event : experiment A H w (l+1) ≤ ∑ q ∈ Finset.range (l+1), f q := by
      have swap (qs : List ℕ) :
          HashStopping.avg w (fun k => (qs.map fun q => HashStopping.trial A H w l q k).sum) = (qs.map f).sum := by
        induction qs with
        | nil => simp [HashStopping.avg]
        | cons q qs ih => simp only [List.map_cons,List.sum_cons,← ih];simp [HashStopping.avg,f,mul_add,tsum_add]
      rw [experiment,PMF.bind_apply]
      calc _ ≤ HashStopping.avg w (fun k => ((List.range (l+1)).map fun q => HashStopping.trial A H w l q k).sum) := by
                  apply tsum_le_tsum;intro k;exact mul_le_mul_right (HashStopping.local_bound ..) _
           _ = _ := by
                  rw [swap]
                  generalize l+1=t
                  induction t with
                  | zero => simp
                  | succ t ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    have finite (q : ℕ) : f q ≠ ⊤ := by
      apply ne_top_of_le_ne_top ENNReal.one_ne_top
      calc _ ≤ ∑' k, uniformWord w k*1 := by
                 apply tsum_le_tsum;intro k
                 apply mul_le_mul_right
                 apply le_trans (PMF.toOuterMeasure_mono _ (Set.subset_univ _))
                 simp [PMF.toOuterMeasure_apply]
           _ = 1 := by simp
    have evt := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun q _ => finite q) event
    rw [ENNReal.toReal_sum (fun q _ => finite q)] at evt
    have term (q : ℕ) (hq : q∈Finset.range (l+1)) :
        (2:ℝ)^kbits*(f q).toReal ≤ (HashStopping.factor M w q : ℝ)*A.cost := by
      have hlt := Finset.mem_range.mp hq
      have oh := hard (l+1-q) (by omega) (by omega) (HashStopping.inverter M A w q)
      change (2:ℝ)^kbits*(HashStopping.inverter M A w q).solveProb (HashStopping.inversionLaw H w l q) ≤ _ at oh
      rw [HashStopping.gain M A H w l q len law] at oh
      exact oh.trans (by exact_mod_cast HashStopping.cost M A w q)
    have sum := Finset.sum_le_sum term
    rw [←Finset.mul_sum,←Finset.sum_mul] at sum
    push_cast at budget
    unfold WinBits
    apply le_trans (mul_le_mul_of_nonneg_left evt (by positivity))
    apply le_of_mul_le_mul_left (a := (2:ℝ)^kbits) _ (by positivity)
    calc _ = (2:ℝ)^bits*((2:ℝ)^kbits*∑ q ∈ Finset.range (l+1), (f q).toReal) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left sum (by positivity)
         _ = _ := (mul_assoc ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right budget (by positivity)
end Foundations.ChainIndex
