import Definitions.Def_Foundations_ThresholdPrivateRSA

open Foundations
open Foundations.ThresholdPrivateRSA
open SigabaNeo SigabaNeo.Lattices.Algo ThresholdRSAThree ThresholdRSAThreeResidues
open ThresholdRSAResidueTape
variable {n : ℕ} [NeZero n]
open Foundations.ThresholdPrivateRSA

theorem solution (rp : RSA.Params) (p q : ℕ) (hn : n=p*q) (ha : RSA.Admissible rp)
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (masks : PMF (ℤ × ℤ))
    (repr : Word → ZMod n) (A : Machine 1) (pub : Word) :
    (masks.bind fun uv => A.runWith (oracle (together rp (inverseExp p q rp.e) uv.1 uv.2 repr)) pub ()) =
      A.runWith (oracle (fun _ _ m => PMF.pure (toBits (2*rp.primeBits)
        ((repr m)^(inverseExp p q rp.e)).val))) pub () := by
  apply Foundations.ThresholdPrivateRSA.private_run (rp:=rp) (p:=p) (q:=q) (hn:=hn) (ha:=ha) (hpq:=hpq) (masks:=masks) (repr:=repr) (A:=A) (pub:=pub) <;> assumption
