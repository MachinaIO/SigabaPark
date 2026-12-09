import Definitions.Def_Foundations_ROM

/-! # Programming one hidden coordinate in the shared ROM
The simulation keeps the initial programmed binding at the tail of its visible table. Until a
public query names that coordinate both games have identical transitions, including the logs.
The resulting advantage bound is the probability of guessing the coordinate in the ordinary
oracle experiment, for any explicit adversary on any auxiliary input. -/
namespace Foundations.ROM
open SigabaNeo Cslib

def install (s : State) (x y : Word) : State := {s with table := s.table ++ [(x,y)], schemeLog := x::s.schemeLog}

noncomputable def override (p : Params) (x y q : Word) : Game Word := fun s =>
  if q = x then PMF.pure ((s.table.lookup x).getD y,record true s q)
  else hash p true q s

theorem override_rep (p : Params) (x y q : Word) (valid : x.length ≤ p.maxInput) (s : State) :
    (override p x y q s).map (fun r => (r.1,install r.2 x y)) = hash p true q (install s x y) := by
  by_cases eq : q = x
  · subst q
    cases hit : s.table.lookup x with
    | none =>
      rw [hash_hit _ _ _ y _ valid (by simp [install,List.lookup_append,hit,List.lookup])]
      simp [override,hit,install,record]
    | some a =>
      rw [hash_hit _ _ _ a _ valid (by simp [install,List.lookup_append,hit])]
      simp [override,hit,install,record]
  · simp only [override,if_neg eq]
    by_cases len : q.length ≤ p.maxInput
    · have look : (install s x y).table.lookup q = s.table.lookup q := by
        simp [install,List.lookup_append,List.lookup,beq_eq_false_iff_ne.mpr eq]
      cases hit : s.table.lookup q with
      | none =>
        rw [hash_fresh _ _ _ _ len hit,hash_fresh _ _ _ _ len (look.trans hit),PMF.map_comp]
        rfl
      | some a =>
        rw [hash_hit _ _ _ _ _ len hit,hash_hit _ _ _ _ _ len (look.trans hit),PMF.pure_map]
        rfl
    · simp [hash,len,record,install]

theorem hash_logged (p : Params) (q : Word) (s : State) (r : Word × State)
    (hr : r ∈ (hash p true q s).support) : r.2.publicLog = q :: s.publicLog := by
  unfold hash at hr
  split at hr
  · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    rfl
  · rw [PMF.mem_support_pure_iff] at hr
    subst r
    rfl

theorem override_logged (p : Params) (x y q : Word) (s : State) (r : Word × State)
    (hr : r ∈ (override p x y q s).support) : r.2.publicLog = q :: s.publicLog := by
  unfold override at hr
  split at hr
  · rw [PMF.mem_support_pure_iff] at hr
    subst r
    rfl
  · exact hash_logged _ _ _ _ hr

theorem programming_difference (p : Params) (x y input : Word) (valid : x.length ≤ p.maxInput)
    (A : Machine 1) :
    |(((A.runWith (fun q => hash p true q.2) input empty).map Prod.fst) [true]).toReal -
      (((A.runWith (fun q => hash p true q.2) input (program (record false empty x) x y)).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith (fun q => hash p true q.2) input empty) (fun r => x ∈ r.2.publicLog) := by
  let normal := fun q : Fin 1 × Word => hash p true q.2
  let altered := fun q : Fin 1 × Word => override p x y q.2
  have agree : ProbOracleComp.IdenticalUntilBad normal altered (fun s => x ∈ s.publicLog) := by
    apply OracleComp.IdenticalUntilBad.probOracleComp
    constructor
    · intro q s _ a t ht
      by_cases h : q.2 = x
      · have hn : normal q s (a,t) = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun ha =>
          ht (by rw [show t.publicLog = q.2 :: s.publicLog from hash_logged _ _ _ _ ha,h]; simp)
        have ho : altered q s (a,t) = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun ha =>
          ht (by rw [show t.publicLog = q.2 :: s.publicLog from override_logged _ _ _ _ _ _ ha,h]; simp)
        exact hn.trans ho.symm
      · simp [normal,altered,override,h]
    · intro q s hs r hr
      rw [hash_logged _ _ _ _ hr]
      exact List.mem_cons_of_mem _ hs
    · intro q s hs r hr
      rw [override_logged _ _ _ _ _ _ hr]
      exact List.mem_cons_of_mem _ hs
  have proj := ProbOracleComp.runWith_map_state altered normal (fun s => install s x y)
    (fun q s => override_rep p x y q.2 valid s) (A.machine.runOracle A.time input) empty
  have out := congrArg (PMF.map Prod.fst) proj
  simp only [PMF.map_comp] at out
  have same : (A.runWith altered input empty).map Prod.fst =
      (A.runWith normal input (program (record false empty x) x y)).map Prod.fst := out
  exact same ▸ identicalUntilBad A normal altered _ agree input empty

end Foundations.ROM
