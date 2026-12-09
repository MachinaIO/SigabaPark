import Definitions.Def_Foundations_IBEReplayBound
import Definitions.Def_Foundations_IBEReplayLegality
import Definitions.Def_Foundations_IBETapeBirthday
/-! # Selective-to-adaptive accounting on a finite random-oracle tape
The private coin seed is sampled independently of the hash tape. It fixes the
base challenger, setup and the client's private randomness. The sum over
guesses is the number of slots times the average selective signed score. -/
namespace Foundations.IBESelectiveTableGame
open IBESelectiveReplay IBEReplayLegality IBEReplayBound IBEIdentityCollisions
variable {I U : Type} [DecidableEq I] [Fintype U] [Nonempty U] {q N : ℕ}
abbrev T (q N : ℕ) := Table q N
def mean (f : U × T q N → ℚ) :=
  (∑ u, f u)/((Fintype.card U : ℚ)*(N:ℚ)^q)
theorem birthday_gap (base : U → Base (Fin N)) (client : U → Client I ℚ)
    (out : U × T q N → ℚ) (log : U × T q N → List (Action q)) (j : U × T q N → Fin q)
    (hn : 0<N) (run : ∀ u,real (base u.1) u.2 (client u.1) {}=some (out u,log u))
    (challenge : ∀ u, Action.challenge (j u) ∈ log u) (bounded : ∀ u, |out u|≤1) :
    |mean out - mean (fun u : U × T q N =>
      ∑ g : Fin q,score (selective (base u.1) u.2 g (client u.1) {}))| ≤ (q.choose 2 : ℚ)/N := by
  classical
  let uselect (u : U × T q N) := ∑ g : Fin q,score (selective (base u.1) u.2 g (client u.1) {})
  have legal (u : U × T q N) := (all_admissible (log u) [] none (j u)
    (transcript _ _ _ {} _ _ (run u)) (challenge u)).2.2
  have raw := signed_bound (fun u : U × T q N => base u.1) Prod.snd (fun u => client u.1) {}
    (fun _ => 1) (fun _ => by norm_num) out log j run challenge legal
  simp only [one_mul] at raw
  have cap (u : U × T q N) : (if Function.Injective u.2 then (0:ℚ) else |out u|) ≤
      if ¬ Function.Injective u.2 then 1 else 0 := by
    by_cases h : Function.Injective u.2 <;> simp [h,bounded]
  have countBad : (∑ u : U × T q N, if ¬Function.Injective u.2 then (1:ℚ) else 0) =
      (Fintype.card U : ℚ)*(count q N : ℚ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_boole,count,Fintype.card_subtype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have raw' := raw.trans (Finset.sum_le_sum (fun u _ => cap u))
  rw [countBad] at raw'
  have posU : 0<(Fintype.card U : ℚ) := by exact_mod_cast Fintype.card_pos
  have posN : 0<(N:ℚ)^q := pow_pos (by exact_mod_cast hn) _
  unfold mean
  rw [←sub_div,abs_div,abs_of_pos (mul_pos posU posN)]
  calc
    _ ≤ (Fintype.card U * (count q N : ℚ))/(Fintype.card U * (N:ℚ)^q) :=
      div_le_div_of_nonneg_right raw' (by positivity)
    _ = probability q N := by unfold probability;field_simp
    _ ≤ _ := IBETapeBirthday.bound N q hn
end Foundations.IBESelectiveTableGame
