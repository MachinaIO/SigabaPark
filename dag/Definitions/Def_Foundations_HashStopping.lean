import Definitions.Def_Foundations_HashHistory
/-! Boneh–Shoup Theorem 18.5, p. 738. The policy is a closed bit machine invoked on the entire public history each round with fresh coins. A wrong-width reply requests another transcript. On width-w replies the protocol stops. The printed chain starts at iterate n+1, so its reachable inversion challenges are at levels 2 through n+1. -/
namespace Foundations.HashStopping
open SigabaNeo HashHistory

def yAt (H : Word → Word) (k : Word) (n q : ℕ) := IteratePassword.target H k n q
def good (w : ℕ) (H : Word → Word) (y : Word) : Set Word := {z | z.length=w ∧ H z=y}

/-- A width-w reply attempts authentication; any other reply requests the next
honest token. A history machine receives all previously released tokens and the
public key at every decision. Its calls here use fresh independent randomness. -/
noncomputable def play (A : Machine) (w n : ℕ) (H : Word → Word) (k : Word) : List ℕ → PMF Bool
  | [] => PMF.pure false
  | q::qs =>
    let y := yAt H k n q
    (A.run (encodeTuple (words H y q))).bind fun z =>
      if z.length=w then PMF.pure (decide (H z=y)) else play A w n H k qs

noncomputable def trial (A : Machine) (H : Word → Word) (w n q : ℕ) (k : Word) : ENNReal :=
    (A.run (encodeTuple (words H (yAt H k n q) q))).toOuterMeasure (good w H (yAt H k n q))

theorem local_bound (A : Machine) (H : Word → Word) (w n : ℕ) (k : Word) (qs : List ℕ) :
    play A w n H k qs true ≤ (qs.map fun q => trial A H w n q k).sum := by
  classical
  induction qs with
  | nil => simp [play,PMF.pure_apply]
  | cons q qs ih =>
    let y := yAt H k n q
    let μ := A.run (encodeTuple (words H y q))
    let δ := play A w n H k qs true
    have one : play A w n H k (q::qs) true ≤ trial A H w n q k + δ := by
      change (μ.bind _ ) true ≤ μ.toOuterMeasure (good w H y) + δ
      rw [PMF.bind_apply,PMF.toOuterMeasure_apply]
      calc _ ≤ ∑' z, ((good w H y).indicator μ z + μ z*δ) := by
                apply tsum_le_tsum;intro z
                by_cases hz : z.length=w <;> by_cases he : H z=y <;>
                  simp [good,Set.indicator,hz,he,δ,PMF.pure_apply,y] at *
           _ = _ := by rw [tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
    exact one.trans (add_le_add le_rfl ih)

noncomputable def inversionLaw (H : Word → Word) (w n q : ℕ) : PMF (Word × Set Word) :=
    (uniformWord w).map fun k => let y := yAt H k n q; (y,good w H y)
noncomputable def inverter (M A : Machine) (w q : ℕ) := (HashHistory.machine M w q).andThenLin A
noncomputable def factor (M : Machine) (w q : ℕ) := 500000*(overhead w q*M.cost^6)
theorem cost (M A : Machine) (w q : ℕ) : (inverter M A w q).cost ≤ factor M w q*A.cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (HashHistory.cost ..)))

noncomputable def avg (w : ℕ) (f : Word → ENNReal) := ∑' k, uniformWord w k * f k
theorem gain (M A : Machine) (H : Word → Word) (w n q : ℕ)
    (hlen : ∀ x : Word, x.length=w → (H x).length=w)
    (hlaw : ∀ x : Word, x.length=w → M.run x=PMF.pure (H x)) :
    (inverter M A w q).solveProb (inversionLaw H w n q) = (avg w (trial A H w n q)).toReal := by
  rw [NumberKit.solveProb_eq,inversionLaw,NumberKit.tsum_map_mul]
  congr 1
  apply tsum_congr;intro k
  by_cases hs : k ∈ (uniformWord w).support
  · have hk := Cslib.BitString.length_of_mem_support_uniformList hs
    have hy := len_cur H w hlen k hk (n+1-q)
    change (yAt H k n q).length=w at hy
    simp only [inverter,Machine.run_andThenLin,HashHistory.run_machine M H w q hlen hlaw (yAt H k n q) hy,PMF.pure_bind,trial]
  · simp [(PMF.apply_eq_zero_iff ..).mpr hs]

noncomputable def expMass (w n : ℕ) (H : Word → Word) (A : Machine) :=
  ((uniformWord w).bind fun k => play A w n H k (List.range n)) true

theorem summed (w n : ℕ) (H : Word → Word) (A : Machine) :
    expMass w n H A ≤ ∑ q ∈ Finset.range n, avg w (trial A H w n q) := by
  have swap (qs : List ℕ) :
      avg w (fun k => (qs.map fun q => trial A H w n q k).sum) =
      (qs.map fun q => avg w (trial A H w n q)).sum := by
    induction qs with
    | nil => simp [avg]
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,← ih]
      simp [avg,mul_add,tsum_add]
  rw [expMass,PMF.bind_apply]
  calc _ ≤ avg w (fun k => ((List.range n).map fun q => trial A H w n q k).sum) := by
            apply tsum_le_tsum;intro k;exact mul_le_mul_right (local_bound ..) _
       _ = _ := by rw [swap]
                   generalize n = v at * -- keep the summand fixed below
                   let f := fun q => avg w (trial A H w v q)
                   change ((List.range v).map f).sum = ∑ q ∈ Finset.range v, f q
                   generalize v = u
                   induction u with
                   | zero => simp
                   | succ u ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem secure (M A : Machine) (H : Word → Word) (w n sbits kbits : ℕ)
    (hlen : ∀ x : Word, x.length=w → (H x).length=w)
    (hlaw : ∀ x : Word, x.length=w → M.run x=PMF.pure (H x))
    (ow : ∀ q<n, ∀ B : Machine, WinBits kbits B.cost (B.solveProb (inversionLaw H w n q)))
    (budget : (2:ℝ)^sbits * (∑ q ∈ Finset.range n, factor M w q : ℕ) ≤ 2^kbits) :
    WinBits sbits A.cost (expMass w n H A).toReal := by
  classical
  have total (μ : PMF Word) (E : Set Word) : μ.toOuterMeasure E ≤ 1 := by
    calc _ ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure_mono (Set.subset_univ _)
         _ = _ := by simp [PMF.toOuterMeasure_apply]
  have finite (q : ℕ) : avg w (trial A H w n q) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc _ ≤ ∑' k, uniformWord w k * 1 := by
                apply tsum_le_tsum;intro k
                exact mul_le_mul_right (total _ _) _
         _ = 1 := by simp
  have bs := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun q _ => finite q) (summed w n H A)
  rw [ENNReal.toReal_sum (fun q _ => finite q)] at bs
  have inv (q : ℕ) (hq : q ∈ Finset.range n) :
      (2:ℝ)^kbits * (avg w (trial A H w n q)).toReal ≤ (factor M w q : ℝ)*A.cost := by
    have h := ow q (Finset.mem_range.mp hq) (inverter M A w q)
    unfold WinBits at h
    rw [gain M A H w n q hlen hlaw] at h
    exact h.trans (by exact_mod_cast cost M A w q)
  have all := Finset.sum_le_sum inv
  rw [← Finset.mul_sum,← Finset.sum_mul] at all
  push_cast at budget
  unfold WinBits
  calc _ ≤ (2:ℝ)^sbits * ∑ q ∈ Finset.range n, (avg w (trial A H w n q)).toReal :=
              mul_le_mul_of_nonneg_left bs (by positivity)
       _ ≤ _ := by
         apply (le_of_mul_le_mul_left (a := (2:ℝ)^kbits) _ (by positivity))
         calc _ = (2:ℝ)^sbits * ((2:ℝ)^kbits * ∑ q ∈ Finset.range n, (avg w (trial A H w n q)).toReal) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left all (by positivity)
              _ = _ := mul_assoc _ _ _ |>.symm
              _ ≤ _ := mul_le_mul_of_nonneg_right budget (by positivity)
end Foundations.HashStopping
