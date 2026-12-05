import Definitions.Def_Foundations_ThresholdRSAReplies

open Foundations
open Foundations.ThresholdRSAReplies
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdRSAReplies

theorem solution (w e : ℕ) (hw : n<2^w) (hn : 1<n) (i : Fin 3) (c x : (ZMod n)ˣ) (k : ℤ × ℤ)
    (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    (collect w e i 0 jobs).M.run (encodeTuple (wiresIn w e c x k)) =
      PMF.pure (encodeTuple (jobs.map (value w i c x k))) := by
  apply Foundations.ThresholdRSAReplies.full (w:=w) (e:=e) (hw:=hw) (hn:=hn) (i:=i) (c:=c) (x:=x) (k:=k) (hk:=hk) <;> assumption
