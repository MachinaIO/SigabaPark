import Definitions.Def_Foundations_DHROMLiveHitBits
import Definitions.Def_Foundations_DHROMProgrammingBits

/-! # ROM programming in a live interactive-DH experiment
Programming a hash coordinate preserves all live decision answers up to the
first public query at that coordinate. The outer state can itself depend on
the earlier hash answers and decision calls. -/
namespace Foundations.DHROMLiveProgramming
open SigabaNeo Cslib ROM DHROMDecisionHash
variable {k : ℕ} {U : Type}

theorem logged (F : Word → StateT State PMF Word) (O : Fin k × Word → StateT U PMF Word)
    (log : ∀ q s r,r∈(F q s).support → r.2.publicLog=q::s.publicLog)
    (q : Fin (k+1) × Word) (s : State × U) (r : Word × State × U)
    (hr : r∈(host F O q s).support) :
    r.2.1.publicLog=if (route q.1).isNone then q.2::s.1.publicLog else s.1.publicLog := by
  unfold host at hr
  cases eq : route q.1 with
  | none =>
    simp only [eq] at hr
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simpa [eq] using log _ _ _ hz
  | some j =>
    simp only [eq] at hr
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp [eq]

theorem gap (h : ROM.Params) (O : Fin k × Word → StateT U PMF Word)
    (x y input : Word) (room : x.length≤h.maxInput) (A : Machine (k+1)) (u : U) :
    let N := host (ROM.hash h true) O
    |(((A.runWith N input (empty,u)).map Prod.fst) [true]).toReal -
     (((A.runWith N input (install empty x y,u)).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith N input (empty,u)) (fun r => x∈r.2.1.publicLog) := by
  intro N
  let J := host (override h x y) O
  let bad := fun s : State × U => x∈s.1.publicLog
  have orig := logged (ROM.hash h true) O (hash_logged h)
  have alt := logged (override h x y) O (override_logged h x y)
  have eq : ProbOracleComp.IdenticalUntilBad N J bad := by
    apply OracleComp.IdenticalUntilBad.probOracleComp
    constructor
    · intro q s _ a t ht
      cases e : route q.1 with
      | some j => simp [N,J,host,e]
      | none =>
        by_cases hit : q.2=x
        · have zero (F : Fin (k+1) × Word → StateT (State × U) PMF Word)
              (recorded : ∀ r∈(F q s).support,r.2.1.publicLog=q.2::s.1.publicLog) : F q s (a,t)=0 := by
            apply (PMF.apply_eq_zero_iff ..).mpr
            intro mem
            apply ht
            change x∈t.1.publicLog
            rw [show t.1.publicLog=_ from recorded _ mem,hit];simp
          exact (zero N (fun r hr => by simpa [e] using orig q s r hr)).trans
            (zero J (fun r hr => by simpa [e] using alt q s r hr)).symm
        · simp [N,J,host,e,override,hit]
    · intro q s hs r hr
      change x∈r.2.1.publicLog
      rw [orig q s r hr]; split <;> simp_all [bad]
    · intro q s hs r hr
      change x∈r.2.1.publicLog
      rw [alt q s r hr]; split <;> simp_all [bad]
  have repr : ∀ q s,(J q s).map (Prod.map id (fun t : State × U => (install t.1 x y,t.2))) =
      N q (install s.1 x y,s.2) := by
    intro q s
    cases e : route q.1 with
    | some j => simp [N,J,host,e,PMF.map_comp,Function.comp_def,Prod.map]
    | none =>
      simp only [N,J,host,e,PMF.map_comp]
      rw [←override_rep h x y q.2 room s.1,PMF.map_comp]
      rfl
  have trans := ProbOracleComp.runWith_map_state J N (fun t : State × U => (install t.1 x y,t.2))
    repr (A.machine.runOracle A.time input) (empty,u)
  have same : (A.runWith J input (empty,u)).map Prod.fst=(A.runWith N input (install empty x y,u)).map Prod.fst := by
    have out := congrArg (PMF.map Prod.fst) trans
    simp only [PMF.map_comp] at out
    exact out
  rw [←same]
  exact identicalUntilBad A N J bad eq input (empty,u)
end Foundations.DHROMLiveProgramming
