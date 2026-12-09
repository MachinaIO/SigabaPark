import Definitions.Def_Foundations_ThresholdRSAThree
import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-! Exercise 22.9(c), RSA on its unit domain. Encryption samples a unit,
raises it to the public exponent, and encrypts under the key derived from
that unit. The simulator knows the sampled preimage for every auxiliary
query. Acceptance is averaged over the dealer's two independent interval
masks. The per-bit statistical error at fixed valid keys is at most d/n². -/
namespace Foundations.ThresholdRSAThree
open Cslib
variable {n : ℕ} [NeZero n] {Msg Ct : Type}

abbrev U (n : ℕ) := (ZMod n)ˣ
abbrev Shares (n : ℕ) := Fin 3 → U n × U n
abbrev Query (Msg : Type) := Sum (Msg × Msg) Msg

def Reply (n : ℕ) (Ct : Type) {Msg : Type} : Query Msg → Type
  | .inl _ => U n × Ct
  | .inr _ => (U n × Ct) × Shares n

abbrev AType (n : ℕ) (Msg Ct : Type) :=
  (ℤ × ℤ) → ProbOracleComp (Reply n Ct (Msg := Msg)) Bool

noncomputable def enc (e : ℕ) (encryptBody : U n → Msg → ProbComp Ct) (x : U n) (m : Msg) :=
  (fun z => (x^e,z)) <$> encryptBody x m

noncomputable def lr (e : ℕ) (encryptBody : U n → Msg → ProbComp Ct) (b : Bool) (m : Msg × Msg) := do
  let x ← ProbComp.uniform (U n)
  enc e encryptBody x (if b then m.2 else m.1)

noncomputable def realOracle (d : ℤ) (u v : ℤ) (e : ℕ) (encryptBody : U n → Msg → ProbComp Ct) (b : Bool) :
    (x : Query Msg) → ProbComp (Reply n Ct x)
  | .inl x => lr e encryptBody b x
  | .inr m => do
    let x ← ProbComp.uniform (U n)
    let ct ← enc e encryptBody x m
    pure (ct,fun j => response ct.1 (keys d u v j))

noncomputable def subOracle (i : Fin 3) (k : ℤ × ℤ) (e : ℕ) (encryptBody : U n → Msg → ProbComp Ct) :
    (x : Query Msg) → ProbOracleComp (fun _ : Msg × Msg => U n × Ct) (Reply n Ct x)
  | .inl x => ProbOracleComp.query x
  | .inr m => ProbOracleComp.sample do
    let x ← ProbComp.uniform (U n)
    let ct ← enc e encryptBody x m
    pure (ct,simulate i k ct.1 x)

noncomputable def win (P : ProbComp Bool) := (ProbComp.eval P true).toReal

theorem win_bounds (P : ProbComp Bool) : 0 ≤ win P ∧ win P ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,by simpa [win] using ENNReal.toReal_mono ENNReal.one_ne_top ((ProbComp.eval P).coe_le_one true)⟩

noncomputable def reducedTest (i : Fin 3) (e : ℕ) (encryptBody : U n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) (k : ℤ × ℤ) := win
    ((ProbOracleComp.simulate (subOracle i k e encryptBody) (A k)).run (lr e encryptBody b))

/-- The inverse change from the corrupt exponent pair to the dealer masks. -/
def unmask (i : Fin 3) (d : ℤ) (k : ℤ × ℤ) := (if i=1 then k.1+d else k.1, if i=2 then k.2+d else k.2)

theorem unmask_keys (i : Fin 3) (d : ℤ) (u v : ℤ) : unmask i d (keys d u v i) = (u,v) := by
  fin_cases i <;> simp [unmask,keys]

theorem keys_unmask (i : Fin 3) (d : ℤ) (k : ℤ × ℤ) :
    keys d (unmask i d k).1 (unmask i d k).2 i = k := by
  fin_cases i <;> simp [unmask,keys]

noncomputable def realTest (i : Fin 3) (e d : ℕ) (encryptBody : U n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) (k : ℤ × ℤ) :=
  let r := unmask i d k
  win ((A k).run (realOracle d r.1 r.2 e encryptBody b))

theorem test_eq (i : Fin 3) (e d : ℕ) (encryptBody : U n → Msg → ProbComp Ct)
    (h : ∀ x : U n, (x^e)^(d:ℤ)=x) (A : AType n Msg Ct) (b : Bool) :
    realTest i e d encryptBody A b = reducedTest i e encryptBody A b := by
  funext k
  unfold realTest reducedTest
  dsimp only
  rw [ProbOracleComp.run_simulate]
  congr 2
  funext z
  cases z with
  | inl z => exact (ProbOracleComp.run_query ..).symm
  | inr m =>
    change _ = (ProbOracleComp.sample _).run _
    rw [ProbOracleComp.run_sample]
    unfold realOracle
    dsimp only
    congr 1
    funext x
    dsimp only [enc]
    simp only [bind_map_left]
    congr 1
    funext y
    have he := simulate_real (d : ℤ) (unmask i d k).1 (unmask i d k).2 (x^e) i
    rw [h,keys_unmask] at he
    simp [he]

noncomputable def realGame (i : Fin 3) (e d : ℕ) (encryptBody : U n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) := observe n d i (realTest i e d encryptBody A b)

/-- Ordinary left/right game, with two independent uniform positive interval masks. -/
noncomputable def reducedGame (i : Fin 3) (e : ℕ) (encryptBody : U n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) := observe n 0 i (reducedTest i e encryptBody A b)

open Foundations.ThresholdRSASplit in
theorem shift_bound (n d : ℕ) (hn : 0 < n) (test : ℤ → ℝ)
    (h : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |testShare n d test - testShare n 0 test| ≤ (d:ℝ) / n^2 := by
  let S := fun (k N : ℕ) => ∑ r ∈ Finset.range N, test ((r:ℤ)+1-k)
  have shift (k N : ℕ) : S (k+1) N - S k N =
      test (-(k:ℤ)) - test ((N:ℤ)-k) := by
    induction N with
    | zero => simp [S]
    | succ N ih =>
      simp only [S, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
      rw [show (N:ℤ)+1-(k+1) = N-k by ring]
      linarith
  have bound (k : ℕ) : |S k (n^2) - S 0 (n^2)| ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := abs_sub_le (S (k+1) (n^2)) (S k (n^2)) (S 0 (n^2))
      rw [shift] at e
      have ends : |test (-(k:ℤ)) - test (((n^2:ℕ):ℤ)-k)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(h (-(k:ℤ))).1, (h (((n^2:ℕ):ℤ)-k)).2],
                    by linarith [(h (-(k:ℤ))).2, (h (((n^2:ℕ):ℤ)-k)).1]⟩
      simp only [Nat.cast_succ]
      linarith
  change |S d (n^2) / _ - S 0 (n^2) / _| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (bound d) (sq_nonneg _)

theorem bit_error (i : Fin 3) (e d : ℕ) (encryptBody : U n → Msg → ProbComp Ct)
    (h : ∀ x : U n, (x^e)^(d:ℤ)=x) (A : AType n Msg Ct) (b : Bool) :
    |realGame i e d encryptBody A b - reducedGame i e encryptBody A b| ≤ (d:ℝ)/n^2 := by
  unfold realGame reducedGame
  rw [test_eq i e d encryptBody h]
  exact single_view_bound n d (NeZero.pos n) i _ (fun _ => win_bounds _) (shift_bound n d (NeZero.pos n))

end Foundations.ThresholdRSAThree
