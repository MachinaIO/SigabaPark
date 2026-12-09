import Definitions.Def_Foundations_ThresholdRSAResponsePort

open Foundations
open Foundations.ThresholdRSAResponsePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAResponsePort

theorem Foundations.ThresholdRSAResponsePort.signed_server (w e : ℕ) (c : (ZMod n)ˣ) (k : ℤ × ℤ) (hw : n<2^w) (hn : 1<n)
    (h1 : k.1.natAbs<2^e) (h2 : k.2.natAbs<2^e) :
    (server w e).M.run (encodeTuple (fields w e c k)) =
      PMF.pure (encodeTuple [word w (ThresholdRSAThree.response c k).1,word w (ThresholdRSAThree.response c k).2]) := by
  sorry
