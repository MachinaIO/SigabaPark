import Definitions.Def_Foundations_BallotElectionBits

open Foundations
open Cslib Probability Probability.PMF ElGamalStatementSigma BallotProofGeneration BallotProofCompression
open BallotElectionHybrid ElGamalBitCoins SigmaCompose Crypto.Protocols.SigmaProtocol
open scoped ENNReal
open Foundations.BallotElectionBits

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G] (g : G) (inj : Function.Injective (fun z : ZMod q => z • g)) (t : ℕ)
    (s : Board G (ZMod q) q) (A : Observe G (ZMod q) q) (xs ys : List Bool) (len : xs.length=ys.length) (ε : ℝ≥0∞)
    (ddh : ∀ pre suf b,pre.length+1+suf.length=xs.length →
      CloseTo (BallotDDHPrivacy.dh (q:=q) g (BallotElectionHybrid.test g (identityChallenge q) s A pre suf b))
        (BallotDDHPrivacy.random q g (BallotElectionHybrid.test g (identityChallenge q) s A pre suf b)) ε) :
    CloseTo (game g t s A xs) (game g t s A ys)
      (xs.length*(2*((s.2.length+xs.length : ℕ)*(q : ℝ≥0∞)⁻¹+ε))+2*((1+5*xs.length : ℕ)*error q t)) := by
  classical
  exact BallotElectionBits.privacy g inj t s A xs ys len ε ddh
