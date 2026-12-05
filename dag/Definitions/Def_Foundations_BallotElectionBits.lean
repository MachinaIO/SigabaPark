import Definitions.Def_Foundations_BallotElectionHybrid
import Definitions.Def_Foundations_ElGamalBitCoins
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-! Fixed-precision election. There is one modular draw for the key, and five
per ballot: encryption randomness, three OR-proof scalars, and a tentative
fresh oracle answer. A cache hit discards that last draw. -/
namespace Foundations.BallotElectionBits
open Cslib Probability Probability.PMF ElGamalStatementSigma BallotProofGeneration BallotProofCompression
open BallotElectionHybrid ElGamalBitCoins SigmaCompose Crypto.Protocols.SigmaProtocol
open scoped ENNReal
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
abbrev identityChallenge (q : ℕ) := Function.Embedding.refl (ZMod q)
noncomputable def error (q t : ℕ) := ENNReal.ofReal (((2^t%q:ℕ):ℝ)/(2:ℝ)^t)

private theorem draws (t n : ℕ) : CloseTo (LinearSigma.draws q t n) (uniformOfFintype (Fin n → ZMod q))
    (n*error q t) := by
  rw [SigmaVectorContinuation.draws_iid,←iid_uniformOfFintype]
  have h := (dist_iid_le (LinearSigma.draw q t) (uniformOfFintype (ZMod q)) n).trans
    (mul_le_mul_of_nonneg_left (show dist (LinearSigma.draw q t) (uniformOfFintype (ZMod q))≤_ from
      by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^t) q) (by positivity))
  simpa [error,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤n)] using closeTo_of_dist_le_ofReal h

private theorem scalar (t : ℕ) : CloseTo (LinearSigma.draw q t) (uniformOfFintype (ZMod q)) (error q t) :=
  closeTo_of_dist_le_ofReal (by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^t) q)

theorem rows (g : G) (x : Witness q) (y : ElGamalStatementSigma.Cipher G) :
    (uniformOfFintype (Coins q)).map (fun w => (commit g x y w, response x w))=
      (bitP g (identityChallenge q)).prover x (choices g y) := by
  rw [←iid_uniformOfFintype]
  cases x <;>
    simp [identityChallenge,bitP,orP,pair,cp,RepeatedID.liftProtocol,chaumPedersen,linear,
      linearSimulate,ElGamalBitCoins.commit,response,ElGamalBitCoins.simulated,lin,choices,iid,monad_bind_eq_bind,
      PMF.pure_map,PMF.bind_pure_comp,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

  all_goals simp only [←PMF.bind_pure_comp,Function.comp_def];rfl

def install (s : Board G (ZMod q) q) (y : ElGamalStatementSigma.Cipher G) (t : First G) (z : ZMod q → ZMod q × ZMod q × ZMod q) (coin : ZMod q) :=
  match s.2.lookup (y,t) with
  | some c => post s y (compact c (z c),s.2)
  | none => post s y (output y s.2 coin (t,z coin))

noncomputable def step (g : G) (D : PMF (ZMod q)) (V : PMF (Coins q)) (pk : G) (b : Bool) (s : Board G (ZMod q) q) :=
  D.bind fun r => V.bind fun w =>
    let y := encrypt g pk r b
    D.map (install s y (commit g (wit r b) y w) (response (wit r b) w))

theorem ideal_step (g pk : G) (b : Bool) (s : Board G (ZMod q) q) :
    step g (uniformOfFintype _) (uniformOfFintype _) pk b s = vote g (identityChallenge q) pk b s := by
  unfold step vote
  apply congrArg (PMF.bind _);funext r
  let y := encrypt g pk r b
  simp only [BallotOraclePrivacy.real,PMF.map_bind,←rows,PMF.bind_map,Function.comp_def]
  apply congrArg (PMF.bind _);funext w
  unfold install
  split <;> rename_i he <;> simp [he,PMF.map_comp,Function.comp_def]
  exact PMF.map_const ..

theorem local_error (g pk : G) (b : Bool) (s : Board G (ZMod q) q) (t : ℕ) :
    CloseTo (step g (LinearSigma.draw q t) (LinearSigma.draws q t 3) pk b s)
      (vote g (identityChallenge q) pk b s) (5*error q t) := by
  rw [←ideal_step]
  apply (CloseTo.bind (scalar t) (fun r _ => CloseTo.bind (draws t 3) (fun w _ => (scalar t).map _))).mono
  apply le_of_eq;ring

noncomputable def run (g : G) (t : ℕ) (pk : G) : List Bool → Board G (ZMod q) q → PMF (Board G (ZMod q) q)
  | [],s => PMF.pure s
  | b::bs,s => (step g (LinearSigma.draw q t) (LinearSigma.draws q t 3) pk b s).bind (run g t pk bs)

noncomputable def game (g : G) (t : ℕ) (s : Board G (ZMod q) q) (A : Observe G (ZMod q) q) (bs : List Bool) :=
  (LinearSigma.draw q t).bind fun a => (run g t (a • g) bs s).bind (A (a • g))

theorem precision (g : G) (t : ℕ) (s : Board G (ZMod q) q) (A : Observe G (ZMod q) q) (bs : List Bool) :
    CloseTo (game g t s A bs) (BallotElectionHybrid.game g (identityChallenge q) s A bs)
      ((1+5*bs.length : ℕ)*error q t) := by
  have ind (pk : G) (vs : List Bool) (u : Board G (ZMod q) q) :
      CloseTo (run g t pk vs u) (election g (identityChallenge q) pk vs u) ((5*vs.length : ℕ)*error q t) := by
    induction vs generalizing u with
    | nil => simpa [run,election] using CloseTo.refl (PMF.pure u)
    | cons b vs ih =>
      apply ((local_error g pk b u t).bind (fun a _ => ih a)).mono
      simp only [List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      apply le_of_eq;ring
  apply ((scalar t).bind (fun a _ => (ind (a • g) bs s).bind_left _)).mono
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  apply le_of_eq;ring
theorem privacy (g : G) (inj : Function.Injective (fun z : ZMod q => z • g)) (t : ℕ)
    (s : Board G (ZMod q) q) (A : Observe G (ZMod q) q) (xs ys : List Bool) (len : xs.length=ys.length) (ε : ℝ≥0∞)
    (ddh : ∀ pre suf b,pre.length+1+suf.length=xs.length →
      CloseTo (BallotDDHPrivacy.dh (q:=q) g (BallotElectionHybrid.test g (identityChallenge q) s A pre suf b))
        (BallotDDHPrivacy.random q g (BallotElectionHybrid.test g (identityChallenge q) s A pre suf b)) ε) :
    CloseTo (game g t s A xs) (game g t s A ys)
      (xs.length*(2*((s.2.length+xs.length : ℕ)*(q : ℝ≥0∞)⁻¹+ε))+2*((1+5*xs.length : ℕ)*error q t)) := by
  have hy := precision g t s A ys
  rw [←len] at hy
  have hx := precision g t s A xs
  have ideal := BallotElectionHybrid.privacy g _ inj s A xs ys len ε ddh
  exact (hx.trans (ideal.trans hy.symm)).mono (by apply le_of_eq;ring)
end Foundations.BallotElectionBits
