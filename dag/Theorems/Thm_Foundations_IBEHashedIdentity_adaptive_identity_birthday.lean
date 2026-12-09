import Definitions.Def_Foundations_IBEHashedIdentity

open Foundations Foundations.IBEHashedIdentity
open SigabaNeo Cslib RandomOracle
open scoped ENNReal
variable {I D : Type}

theorem Foundations.IBEHashedIdentity.adaptive_identity_birthday [BEq I] [LawfulBEq I] [Fintype D] [Nonempty D]
    (program : ProbOracleComp (fun _ : I => D) (History I)) (q : ℕ) (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (memoize (fun _ : I => Probability.PMF.uniformOfFintype D)) program []).toOuterMeasure
      {x | conflict x.1 x.2} ≤ (q.choose 2 : ℝ≥0∞)/Fintype.card D := by
  sorry
