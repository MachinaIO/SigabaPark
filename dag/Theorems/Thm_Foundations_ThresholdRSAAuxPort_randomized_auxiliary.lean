import Definitions.Def_Foundations_ThresholdRSAAuxPort

open Foundations
open Foundations.ThresholdRSAAuxPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open PrimeShamirWords (dealer Form)
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAAuxPort

theorem Foundations.ThresholdRSAAuxPort.randomized_auxiliary (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ) (m : Bool)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    (machine rp n b e i).M.run (encodeTuple (setupWords e k m)) =
      (LinearSigma.draws n b 1).map (fun v => answer rp i k m (v 0)) := by
  sorry
