import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.PMF.Bind

/-! # Computational transcript replacement

Boneh–Shoup v0.6, §20.4.2, p. 841. A distinguisher draws the key witness and statement,
simulates the experiment around a single supplied transcript, and returns the impersonation
verdict. A hybrid with Q transcripts makes at most Q times the maximum one-transcript
distinguishing advantage. The continuation may run a single verifier or a repeated game.
-/
namespace Foundations.TranscriptHybrid
variable {K V : Type}

noncomputable def draws {A : Type} (μ : PMF V) : ℕ → (List V → PMF A) → PMF A
  | 0, k => k []
  | n+1, k => μ.bind fun v => draws μ n fun vs => k (v::vs)

variable (keys : PMF K) (real sim : K → PMF V) (finish : K → List V → PMF Bool)

noncomputable def experiment (i j : ℕ) := keys.bind fun k =>
  draws (real k) i fun xs => draws (sim k) j fun ys => finish k (xs++ys)

/-- The reduction first generates an instance, then uses one challenge transcript for that
instance in a context of independently generated real and simulated conversations. -/
noncomputable def one (oracle : K → PMF V) (i j : ℕ) := keys.bind fun k =>
  draws (real k) i fun xs => (oracle k).bind fun v => draws (sim k) j fun ys => finish k (xs++v::ys)

private theorem draws_snoc {A : Type} (μ : PMF V) (i : ℕ) (k : List V → PMF A) :
    draws μ (i+1) k = draws μ i (fun xs => μ.bind fun v => k (xs++[v])) := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    simp only [draws]
    congr 1
    funext v
    exact ih (fun vs => k (v::vs))

theorem hop_real (i j : ℕ) : experiment keys real sim finish (i+1) j =
    one keys real sim finish real i j := by
  unfold experiment one
  congr 1
  funext k
  rw [draws_snoc]
  simp only [List.append_assoc,List.singleton_append]

theorem hop_sim (i j : ℕ) : experiment keys real sim finish i (j+1) =
    one keys real sim finish sim i j := rfl

noncomputable def advantage (i j : ℕ) : ℝ :=
  |(one keys real sim finish real i j true).toReal - (one keys real sim finish sim i j true).toReal|

theorem replacement (Q : ℕ) (δ : ℝ)
    (single : ∀ i<Q, advantage keys real sim finish i (Q-(i+1)) ≤ δ) :
    |(experiment keys real sim finish Q 0 true).toReal -
      (experiment keys real sim finish 0 Q true).toReal| ≤ Q*δ := by
  let H (i : ℕ) := (experiment keys real sim finish i (Q-i) true).toReal
  have step (i : ℕ) (hi : i<Q) : |H (i+1)-H i| ≤ δ := by
    have h := single i hi
    unfold advantage at h
    rw [← hop_real,← hop_sim] at h
    simpa only [H,show Q-(i+1)+1=Q-i by omega] using h
  have total (n : ℕ) (hn : n≤Q) : |H n - H 0| ≤ n*δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ |H (n+1)-H n|+|H n-H 0| := abs_sub_le _ _ _
        _ ≤ δ+n*δ := add_le_add (step n (by omega)) (ih (by omega))
        _ = _ := by push_cast;ring
  simpa only [H,Nat.sub_self,Nat.sub_zero] using total Q le_rfl

theorem repeated (Q r N : ℕ) (δ inversion : ℝ)
    (single : ∀ i<Q, advantage keys real sim finish i (Q-(i+1)) ≤ δ)
    (fork : (experiment keys real sim finish 0 Q true).toReal ≤
      (r:ℝ)/N + Real.sqrt (r*inversion)) :
    (experiment keys real sim finish Q 0 true).toReal ≤
      (r:ℝ)/N + Real.sqrt (r*inversion) + Q*δ := by
  linarith [le_abs_self ((experiment keys real sim finish Q 0 true).toReal -
    (experiment keys real sim finish 0 Q true).toReal), replacement keys real sim finish Q δ single]
end Foundations.TranscriptHybrid
