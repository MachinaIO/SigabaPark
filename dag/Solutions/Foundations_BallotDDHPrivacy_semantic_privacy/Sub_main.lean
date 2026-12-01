import Definitions.Def_Foundations_BallotDDHPrivacy

open Foundations
open Cslib Probability Probability.PMF ElGamalStatementSigma
open BallotProofCompression BallotProofGeneration
open scoped ENNReal
open Foundations.BallotDDHPrivacy

theorem solution {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [AddCommGroup C] [Fintype C] [DecidableEq C] [Fintype G] (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (s : Log G C) (A : Observer G C q) (ε : Bool → ℝ≥0∞)
    (ddh : ∀ b,CloseTo (dh (q:=q) g (test g ι s A b))
        (random q g (test g ι s A b)) (ε b)) :
    CloseTo (ballot g ι s A false) (ballot g ι s A true)
      (2*(s.length*(q : ℝ≥0∞)⁻¹)+ε false+ε true) := by
  classical
  exact BallotDDHPrivacy.close g ι inj s A ε ddh
