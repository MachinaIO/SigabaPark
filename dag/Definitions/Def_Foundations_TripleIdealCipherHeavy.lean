import Definitions.Def_Foundations_TripleIdealCipherFrozen

/-! The heavy-query event in Bellare–Rogaway Lemma 8. The ideal transcript can
depend on every standard and public reply. Secret labels are independent of that
transcript, so repeated queries and coincident secret labels can be counted directly. -/
namespace Foundations.TripleIdealCipher.Heavy
open PermutationDomains Frozen Cslib.Probability.PMF
variable {K X : Type} [Fintype K] [DecidableEq K]

def hits (ks : Keys K) (t : List (Entry K X)) : ℕ :=
  t.countP (fun e => e.1 == ks.1) + t.countP (fun e => e.1 == ks.2.1) +
    t.countP (fun e => e.1 == ks.2.2)

private theorem total (t : List (Entry K X)) :
    ∑ ks : Keys K, hits ks t = 3*t.length*(Fintype.card K)^2 := by
  classical
  induction t with
  | nil => simp [hits]
  | cons e t ih =>
    have inc (ks : Keys K) : hits ks (e::t) = hits ks t +
        (if e.1=ks.1 then 1 else 0) + (if e.1=ks.2.1 then 1 else 0) + (if e.1=ks.2.2 then 1 else 0) := by
      simp only [hits,List.countP_cons,beq_iff_eq]
      omega
    simp_rw [inc]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,ih]
    simp only [Keys,Fintype.sum_prod_type]
    simp [Fintype.card_prod,List.length_cons,apply_ite,Finset.mul_sum,mul_ite]
    ring

theorem count (t : List (Entry K X)) (h : ℕ) :
    (Finset.univ.filter (fun ks : Keys K => h ≤ hits ks t)).card*h ≤
      3*t.length*(Fintype.card K)^2 := by
  classical
  rw [← total t]
  calc
    _ = ∑ ks : Keys K, if h ≤ hits ks t then h else 0 := by
      rw [← Finset.sum_filter];simp
    _ ≤ _ := Finset.sum_le_sum fun ks _ => by split <;> omega

private theorem length_le {I : Type} (ask : Ask I X) (p : Tables I X) (q : ℕ) :
    (log ask p q).length ≤ q := by
  induction q with
  | zero => rfl
  | succ q ih => cases hc : ask (log ask p q) <;> simp [log,hc] <;> omega

/-- The fraction of independently chosen secret triples with a heavy query count,
conditional on the entire ideal table and the entire adaptive transcript. -/
theorem tail [Nonempty K] (ask : Ask (Option K) X) (p : Tables (Option K) X) (q h : ℕ)
    (hh : 0<h) :
    ((uniformOfFintype (Keys K)).toOuterMeasure
      {ks | h ≤ hits ks (publicOnly (log ask p q))}).toReal ≤
        3*(q:ℝ)/((h:ℝ)*Fintype.card K) := by
  classical
  let t := publicOnly (log ask p q)
  have lp (s : List (Entry (Option K) X)) : (publicOnly s).length ≤ s.length := by
    induction s with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨u,xy⟩ := e
      cases u <;> simp [publicOnly] at * <;> omega
  have ht : t.length ≤ q := (lp _).trans (length_le ask p q)
  have hc := (count t h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ht))
  have hk : (0:ℝ) < Fintype.card K := by positivity
  have hr : (0:ℝ)< h := by exact_mod_cast hh
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Keys,Fintype.card_prod,Nat.cast_mul, Set.mem_setOf_eq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast at *
  have hc' : ((Finset.univ.filter (fun ks : Keys K => h ≤ hits ks t)).card:ℝ)*h ≤
      3*q*(Fintype.card K : ℝ)^2 := by exact_mod_cast hc
  convert mul_le_mul_of_nonneg_right hc' hk.le using 1 <;> ring

end Foundations.TripleIdealCipher.Heavy
