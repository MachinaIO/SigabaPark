import Definitions.Def_Foundations_ROMPRF
import Definitions.Def_Foundations_ROMMixture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Probability.PMF.EventBind

/-! # Secret-prefix ROM PRF games (Boneh–Shoup Theorem 8.9)
The real lazy table uses an injective change of names for its coordinates: the secret-prefix
row is stored under a private tag, all other words under a public tag. In the ideal experiment
the private and public tags are disjoint even when a public query starts with the key. Public
submissions are logged before applying the length check. -/
namespace Foundations.ROMPrefix
open SigabaNeo Cslib ROM
open scoped ENNReal

abbrev S := Table × List Word
abbrev Port := Fin 2 × Word

def address (k m : Word) : Word :=
  if m.take k.length = k then false :: m.drop k.length else true :: m

theorem address_injective (k : Word) : Function.Injective (address k) := by
  intro a b hab
  unfold address at hab
  split at hab <;> split at hab <;> simp_all
  calc a = a.take k.length ++ a.drop k.length := (List.take_append_drop ..).symm
       _ = b.take k.length ++ b.drop k.length := by congr 1 <;> simp_all
       _ = b := List.take_append_drop ..

theorem address_row (k x : Word) : address k (k ++ x) = false :: x := by simp [address]

noncomputable def readKey (m : ℕ) (key : Word) (s : S) (log : List Word) : PMF (Word × S) :=
  (memoize (fun _ => uniformWord m) key s.1).map fun r => (r.1,r.2,log)

noncomputable def step (κ L m : ℕ) (ideal : Bool) (k : Word) (q : Port) : StateT S PMF Word :=
  fun s => if q.1 = 0 then
    if q.2.length ≤ L then readKey m (false :: q.2) s s.2 else PMF.pure ([],s)
  else if q.2.length ≤ κ+L then
    readKey m (if ideal then true :: q.2 else address k q.2) s (q.2::s.2)
  else PMF.pure ([],s.1,q.2::s.2)

noncomputable def run (κ L m : ℕ) (ideal : Bool) (k : Word) (A : Machine 2) (input : Word) :=
  A.runWith (step κ L m ideal k) input ([],[])

theorem independent (κ L m : ℕ) (k : Word) :
    step κ L m true k = step κ L m true [] := rfl

theorem log_step (κ L m : ℕ) (b : Bool) (k : Word) (q : Port) (s : S) (r : Word × S)
    (hr : r ∈ (step κ L m b k q s).support) : r.2.2 = if q.1 = 0 then s.2 else q.2::s.2 := by
  unfold step at hr
  split at hr <;> rename_i h <;> simp only [h,ite_true,ite_false]
  all_goals split at hr
  all_goals first
    | obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr; rfl
    | rw [PMF.mem_support_pure_iff] at hr; subst r; rfl

def Bad (k : Word) (s : S) : Prop := k ∈ s.2.map (List.take k.length)

theorem agree (κ L m : ℕ) (k : Word) : ProbOracleComp.IdenticalUntilBad
    (step κ L m true []) (step κ L m false k) (Bad k) := by
  apply OracleComp.IdenticalUntilBad.probOracleComp
  constructor
  · intro q s _ a t ht
    by_cases port : q.1 = 0
    · simp [step,port]
    by_cases hit : q.2.take k.length = k
    · have zero (b : Bool) (key : Word) : step κ L m b key q s (a,t) = 0 := by
        apply (PMF.apply_eq_zero_iff ..).mpr
        intro hr
        have hl := log_step κ L m b key q s (a,t) hr
        apply ht
        simp [Bad,show t.2 = q.2 :: s.2 by simpa [port] using hl,hit]
      rw [zero,zero]
    · simp [step,port,address,hit]
  all_goals
    intro q s hs r hr
    unfold Bad at *
    rw [log_step _ _ _ _ _ q s r hr]
    split <;> simp_all

noncomputable def experiment (κ L m : ℕ) (ideal : Bool) (A : Machine 2) (input : Word) :=
  (uniformWord κ).bind fun k => run κ L m ideal k A input

theorem fixed_difference (κ L m : ℕ) (k : Word) (A : Machine 2) (input : Word) :
    |(((run κ L m true [] A input).map Prod.fst) [true]).toReal -
      (((run κ L m false k A input).map Prod.fst) [true]).toReal| ≤
      prob (run κ L m true [] A input) (fun r => Bad k r.2) :=
  ROM.identicalUntilBad A _ _ _ (agree κ L m k) input ([],[])

def kHit (κ : ℕ) (k : Word) (s : S) : Prop := k ∈ s.2.map (List.take κ)

/-- A bound on actual adversarial hash submissions in the key-independent ideal game. -/
def Budget (κ L m Q : ℕ) (A : Machine 2) (input : Word) :=
  ∀ r ∈ (run κ L m true [] A input).support, r.2.2.length ≤ Q

theorem budget_clock (κ L m : ℕ) (A : Machine 2) (input : Word) : Budget κ L m A.time A input := by
  rintro ⟨a,t⟩ hr
  have bound := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  rw [← Nat.zero_add A.time]
  apply OracleComp.IsCostBounded.measure_le bound _ (fun s : S => s.2.length) _ hr
  intro q s a' t' ht
  cases q with
  | inl j =>
    change (a',t') ∈ (StateT.lift (ProbComp.unifOracle j) s).support at ht
    simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at ht
    obtain ⟨_,_,_,rfl⟩ := ht
    simp
  | inr q =>
    have hl := log_step κ L m true [] q s (a',t') ht
    by_cases hq : q.1 = 0 <;> simp [hq] at hl <;> simp [hl]

theorem advantage_le (κ L m Q : ℕ) (A : Machine 2) (input : Word) (cap : Budget κ L m Q A input) :
    |outputsOne (experiment κ L m true A input) - outputsOne (experiment κ L m false A input)| ≤
      Q / (2:ℝ)^κ := by
  let N := run κ L m true [] A input
  let D := uniformWord κ
  let joint := D.bind fun k => N.map (k,·)
  let E := fun r : Word × (Word × S) => kHit κ r.1 r.2.2
  have marginal (b : Bool) : outputsOne (experiment κ L m b A input) =
      ((D.bind fun k => (run κ L m b k A input).map Prod.fst) [true]).toReal := by
    rw [← PMF.map_bind,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rfl
  rw [marginal,marginal]
  have diff := ROMMixture.average D (fun k => (run κ L m true k A input).map Prod.fst)
    (fun k => (run κ L m false k A input).map Prod.fst) [true] (fun _ => N)
    (fun k => {r | kHit κ k r.2}) (fun k hk => by
      have len := BitString.mem_support_uniformList_iff.mp hk
      have hind : run κ L m true k A input = N := by change A.runWith (step κ L m true k) _ _ = _; rw [independent κ L m k]; rfl
      rw [hind]
      change _ ≤ prob N (fun r => k ∈ r.2.2.map (List.take κ))
      simpa only [Bad,len] using fixed_difference κ L m k A input)
  apply diff.trans
  change prob joint E ≤ _
  have swap : joint = N.bind fun r => D.map (fun k => (k,r)) := by
    simp only [joint,PMF.map,Function.comp_def]
    exact PMF.bind_comm .. 
  unfold prob
  rw [swap]
  have hb : (N.bind fun r => D.map (fun k => (k,r))).toOuterMeasure {r | E r} ≤
      (Q:ℝ≥0∞) * (1/2^κ) := by
    rw [PMF.toOuterMeasure_bind_apply,← one_mul ((Q:ℝ≥0∞)*(1/2^κ)),← N.tsum_coe,
      ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro r
    by_cases hr : r ∈ N.support
    · apply mul_le_mul' le_rfl
      rw [PMF.toOuterMeasure_map_apply]
      let candidates := (r.2.2.map (List.take κ)).toFinset
      have eset : (fun k => (k,r)) ⁻¹' {z | E z} = (candidates : Set Word) := by
        ext k
        simp [E,kHit,candidates]
      rw [eset]
      apply (BitString.toOuterMeasure_uniformList_finset_le κ candidates).trans
      rw [N.tsum_coe]
      apply mul_le_mul' _ le_rfl
      exact_mod_cast List.toFinset_card_le _ |>.trans ((List.length_map ..).le.trans (cap r hr))
    · simp [(PMF.apply_eq_zero_iff ..).mpr hr]
  have hr := ENNReal.toReal_mono (by finiteness) hb
  simpa [div_eq_mul_inv] using hr
end Foundations.ROMPrefix
