import Definitions.Def_Foundations_RSARevealSampling

/-! # The RSA reveal comparison over generated prime pairs

Boneh–Shoup Lemma 13.6, Attack Game 13.4. Both adversaries receive the same
public modulus. The comparison averages over the RSA key distribution and the
adversary's coins. The image interval is exactly 1 through 2^(2ℓ−2). -/
namespace Foundations.RSARevealKeyGame
open Cslib.Probability.PMF RSARevealResidues RSARevealRange RSARevealExperiment RevealInversion
open scoped BigOperators

abbrev Pair (l e : ℕ) := ↥(RSA.primePairs l e)
def modulus {l e : ℕ} (k : Pair l e) := k.val.1*k.val.2
instance {l e : ℕ} (k : Pair l e) : NeZero (modulus k) :=
  ⟨Nat.ne_of_gt (RSATDF.MachAssembly.primePairs_facts k.2).2.2.2.1⟩

def targets {l e : ℕ} (hl : 0<l) (k : Pair l e) : Finset (Z (modulus k)) :=
  interval (bound l) (widths hl k.2).1

theorem targets_card {l e : ℕ} (hl : 0<l) (k : Pair l e) :
    (targets hl k).card=2^(2*l-2) ∧ modulus k ≤ 4*(targets hl k).card := by
  have hc : (targets hl k).card=bound l := by simp [targets,interval]
  rw [hc]
  exact ⟨by unfold bound; rw [← pow_add]; congr 1; omega,(widths hl k.2).2⟩

theorem positive {l e : ℕ} (hl : 0<l) (k : Pair l e) : (0 : Z (modulus k))∉targets hl k := by
  intro h
  have hh := (membership _ _ _).mp h
  simpa using hh.1

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]

/-- The attacker receives only the public modulus, its coins and the public
table. Distinct prime orderings with the same product run the same strategy. -/
abbrev Driver (I R : Type) := (n : ℕ) → R → Strategy I (Z n) (Z n)

noncomputable def realRate (l e : ℕ) (hl : 0<l) (t : ℕ) (A : Driver I R) (k : Pair l e) (r : R) :=
  repeated e (A (modulus k) r) t (targets hl k)

noncomputable def inversionRate (l e : ℕ) (hl : 0<l) (t Q : ℕ) (A : Driver I R) (k : Pair l e) (r : R) :=
  (∑ y : Z (modulus k), single Q e (A (modulus k) r) t (targets hl k) y) / modulus k

theorem game (l e Q t : ℕ) (hl : 0<l) (hepos : 0<e) (hkeys : (RSA.primePairs l e).Nonempty)
    (A : Driver I R) (budget : ∀ (k : Pair l e) (r : R) (xs : Roots I e (targets hl k)) i v log,
      run (A (modulus k) r) (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t [] =
        some ((i,v),log) → (log.map Prod.fst).toFinset.card≤Q) :
    (∑ k : Pair l e, ∑ r : R, realRate l e hl t A k r) / ((RSA.primePairs l e).card*Fintype.card R:ℝ) ≤
    2.72*(Q+1)*((∑ k : Pair l e, ∑ r : R, inversionRate l e hl t Q A k r) /
      ((RSA.primePairs l e).card*Fintype.card R:ℝ)) := by
  classical
  have point (k : Pair l e) (r : R) : realRate l e hl t A k r ≤ 2.72*(Q+1)*inversionRate l e hl t Q A k r := by
    have facts := RSATDF.MachAssembly.primePairs_facts k.2
    exact RSARevealSampling.all_challenges (n := modulus k) _ _ _ _ facts.1 facts.2.1 facts.2.2.1 rfl
      ((Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp k.2).1).1).2.2.mul_right
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp k.2).1).2).2.2)
      hepos _ _ _ (positive hl k) (budget k r)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Pair l e))) (fun k _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset R)) (fun r _ => point k r))
  simp_rw [← Finset.mul_sum] at h
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h (by positivity)

end Foundations.RSARevealKeyGame
