import Definitions.Def_Foundations_ThresholdRSAAllReplies

open Foundations
open Foundations.ThresholdRSAAllReplies
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashWires RSAHashStages ThresholdRSAReplies
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAAllReplies

theorem solution (rp : RSA.Params) (e : ℕ) (i : Fin 3) (k : ℤ × ℤ) (x : ZMod n)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    let w := 2*rp.primeBits
    (algorithm rp e i).M.run (encodeTuple (raw w e (x^rp.e) x k)) =
      PMF.pure (result w (ThresholdRSAThreeResidues.simulateAll i k (x^rp.e) x)) := by
  apply Foundations.ThresholdRSAAllReplies.run (rp:=rp) (e:=e) (i:=i) (k:=k) (x:=x) (hw:=hw) (hn:=hn) (he:=he) (hk:=hk) <;> assumption
