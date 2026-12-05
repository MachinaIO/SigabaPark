import Definitions.Def_Foundations_BonehBoyenStrongDHAnswer

/-! # Composed q-SDH solver with public forgery postprocessing
An arbitrary machine may emit a packed fresh-tag forgery. Accepted tapes
are defined by their relation to the hidden q-SDH instance. The explicit
postprocessor converts each such tape into a valid answer. The security
bound charges both the input framer and the two curve calls with the
uniform linear-composition constant.
-/
set_option maxHeartbeats 120000
set_option maxRecDepth 2048
namespace Foundations.BonehBoyen.ForgeryCost
open SigabaNeo Cslib Pairing PuncturedPoints
def good (P : CP) (n : ℕ) (us : List (F P)) : Set Word := {x |
  ∃ a c w blind : F P, a.val=n ∧ blind≠0 ∧ c∉us ∧ w*(a+c)=blind*ExceptionalSchedule.value us a ∧
    x=StrongDHAnswer.forgedTape P a c w blind us}

noncomputable def game (P : CP) (d : ℕ) (us : List (F P)) : SearchLaw :=
  (scalar P.val).map fun a => (encodeTuple (SearchWrapper.fields P.val d a 0 true),good P a us)

noncomputable def solve (P : CP) (d : ℕ) (A : Machine) :=
  SearchWrapper.wrapper (SearchWrapper.lengths P.val d true) (A.andThenLin (StrongDHAnswer.stage P).M)
noncomputable def factor (P : CP) (d : ℕ) := SearchWrapper.factor (SearchWrapper.lengths P.val d true) *
  (500000*(StrongDHAnswer.stage P).bound)

theorem uniform : ∃ c : ℕ, c=500000 ∧ ∀ (P : CP) (d : ℕ) (A : Machine),
    (solve P d A).cost ≤ SearchWrapper.factor (SearchWrapper.lengths P.val d true) *
      (c*(StrongDHAnswer.stage P).bound)*A.cost := by
  refine ⟨500000,rfl,fun P d A => ?_⟩
  let B := StrongDHAnswer.stage P
  let ks := SearchWrapper.lengths P.val d true
  have hc : (A.andThenLin B.M).cost≤500000*A.cost*B.bound :=
    (Machine.cost_andThenLin_le_mul A B.M).trans (Nat.mul_le_mul_left _ B.cost)
  have all := (SearchWrapper.cost ks (A.andThenLin B.M)).trans (Nat.mul_le_mul_left _ hc)
  have rearrange (e t b : ℕ) : e*(500000*t*b)=e*(500000*b)*t := by ring
  exact all.trans_eq (rearrange _ _ _)

private theorem process {ι : Type} (D : PMF ι) (input : ι → Word) (src tgt : ι → Set Word)
    (A B : Machine) (keep : ∀ n x, x∈src n → (B.run x).support ⊆ tgt n) :
    A.solveProb (D.map (fun n => (input n,src n))) ≤
      (A.andThenLin B).solveProb (D.map (fun n => (input n,tgt n))) := by
  classical
  rw [NumberKit.solveProb_eq,NumberKit.solveProb_eq,NumberKit.tsum_map_mul,NumberKit.tsum_map_mul]
  apply ENNReal.toReal_mono
  · apply ne_of_lt
    calc
      _ ≤ ∑' n, D n * 1 := ENNReal.tsum_le_tsum fun n =>
        mul_le_mul_right (Probability.PMF.toOuterMeasure_le_one _ _) _
      _ < ⊤ := by simp
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  rw [Machine.run_andThenLin,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases ok : x∈src n
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (keep n x ok),mul_one]
    exact Set.indicator_le_self _ _ _
  · simp [Set.indicator_of_notMem ok]

attribute [local irreducible] StrongDHAnswer.stage

theorem gain (P : CP) (hq : 3<P.val.q) (d : ℕ) (divisors : List ℕ) (us : List (F P))
    (A : Machine) :
    A.solveProb (game P d us) ≤ (qSDH.problem ⟨P.val,d,divisors⟩).gain (solve P d A) := by
  let B := (StrongDHAnswer.stage P).M
  have keep : ∀ n x, x∈good P n us → (B.run x).support ⊆ SearchWrapper.sdhOK P.val n := by
    rintro n x ⟨a,c,w,blind,rfl,nonzero,fresh,verified,rfl⟩
    exact (StrongDHAnswer.accepted P hq a c w blind us nonzero fresh verified).2
  exact (process (scalar P.val) (fun a => encodeTuple (SearchWrapper.fields P.val d a 0 true))
    (fun n => good P n us) (SearchWrapper.sdhOK P.val) A B keep).trans_eq
    (SearchWrapper.qGain P.val d divisors (A.andThenLin B)).symm

theorem bits (P : CP) (hq : 3<P.val.q) (d H s : ℕ) (divisors : List ℕ) (us : List (F P))
    (hard : qSDH.HardAt ⟨P.val,d,divisors⟩ H) (budget : 2^s*factor P d≤2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (game P d us)) := by
  obtain ⟨c,rflc,hu⟩ := uniform
  have hc := hu P d A
  rw [rflc] at hc
  apply NumberKit.winBits_of_reduction (c:=1) (δ:=0) (by norm_num) (by norm_num) A.one_le_cost
    (by simpa using gain P hq d divisors us A) hc (hard (solve P d A))
  simp only [one_mul,mul_zero,add_zero]
  exact_mod_cast budget
end Foundations.BonehBoyen.ForgeryCost
