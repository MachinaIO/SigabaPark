import Definitions.Def_Foundations_ThresholdRSASplitSecurity

open Foundations Foundations.ThresholdRSASplitSecurity
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ShamirRoot RSAHashWires
open ThresholdRSASplitPayload ThresholdRSASplitAdaptive ThresholdRSASplitGame
variable {n : ℕ} [NeZero n]

theorem solution (A : Machine 2) (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    ∃ j<n^2, let z : ℤ := (j:ℤ)+1
      (attacker A (cap rp F) rp n b e L i z F).cost≤ThresholdRSAWordCost.overhead A.time (cap rp F) (budget rp n b e L F)*A.cost ∧
      |real (n:=n) A rp d e L i F false-real (n:=n) A rp d e L i F true|≤
      |ordinary (n:=n) A rp b e L i F false z-ordinary (n:=n) A rp b e L i F true z|+2*((d:ℝ)/n^2+A.time*(n/2^b)) :=
  Foundations.ThresholdRSASplitSecurity.reduction A rp b d e L i F hw hn he hk key
