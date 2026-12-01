import Definitions.Def_Foundations_BallotElectionHybrid

open Foundations
open Cslib Probability Probability.PMF BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open scoped ENNReal
open Foundations.BallotElectionHybrid

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G] [AddCommGroup C] [Fintype C] [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (s : Board G C q) (A : Observe G C q) (xs ys : List Bool) (len : xs.length=ys.length) (ε : ℝ≥0∞)
    (ddh : ∀ pre suf b,pre.length+1+suf.length=xs.length →
      CloseTo (BallotDDHPrivacy.dh (q:=q) g (test g ι s A pre suf b))
        (BallotDDHPrivacy.random q g (test g ι s A pre suf b)) ε) :
    CloseTo (game g ι s A xs) (game g ι s A ys)
      (xs.length*(2*((s.2.length+xs.length : ℕ)*(q : ℝ≥0∞)⁻¹+ε))) := by
  classical
  exact BallotElectionHybrid.privacy g ι inj s A xs ys len ε ddh
