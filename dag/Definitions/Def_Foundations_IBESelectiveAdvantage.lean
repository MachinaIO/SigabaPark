import Definitions.Def_Foundations_IBESelectiveTableGame
/-! # Quantitative bounded-client selective-to-adaptive reduction
The guess is uniform across all reserved hash slots, including internal key
and challenge lookups. Aborts contribute zero centered score. -/
namespace Foundations.IBESelectiveAdvantage
open IBESelectiveReplay IBESelectiveTableGame IBEReplayBound
variable {I U : Type} [DecidableEq I] [Fintype U] [Nonempty U] {q N : ℕ}
def guessed (base : U → Base (Fin N)) (client : U → Client I ℚ) : ℚ :=
  mean (fun u : U × T q N => ∑ g : Fin q,score (selective (base u.1) u.2 g (client u.1) {}))/q
private theorem normalize (a z loss : ℚ) (k : ℕ) (hk : 0<k) (gap : |a-z|≤loss) :
    |a| ≤ k*|z/k|+loss := by
  have pos : 0<(k:ℚ) := by exact_mod_cast hk
  have e : (k:ℚ)*|z/k|=|z| := by
    rw [abs_div,abs_of_pos pos,mul_comm,div_mul_cancel₀ _ pos.ne']
  have sum : |(a-z)+z| ≤ |a-z|+|z| := abs_add_le (a-z) z
  rw [sub_add_cancel] at sum
  rw [e,add_comm]
  exact sum.trans (add_le_add_left gap |z|)
theorem advantage (base : U → Base (Fin N)) (client : U → Client I ℚ)
    (out : U × T q N → ℚ) (log : U × T q N → List (Action q)) (j : U × T q N → Fin q)
    (hq : 0<q) (hn : 0<N) (run : ∀ u,real (base u.1) u.2 (client u.1) {}=some (out u,log u))
    (challenge : ∀ u,Action.challenge (j u) ∈ log u) (bounded : ∀ u,|out u|≤1) :
    |mean out| ≤ q*|guessed (q:=q) base client| + (q.choose 2 : ℚ)/N := by
  exact normalize _ _ _ q hq (birthday_gap base client out log j hn run challenge bounded)
end Foundations.IBESelectiveAdvantage
