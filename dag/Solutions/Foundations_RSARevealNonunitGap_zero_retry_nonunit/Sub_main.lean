import Definitions.Def_Foundations_RSARevealNonunitGap

open Foundations Foundations.RSARevealNonunitGap SigabaNeo Foundations.RSARevealResidues Foundations.RevealInversion

theorem solution (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (n b t : ℕ) [NeZero n]
    [Nontrivial (Z n)] (strategy : Strategy (Fin 1) (Z n) (Z n)) (flag : Bool)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hb : b<n) (he : 0<rp.e) :
    RSARevealFixedMask.fixed rp.e b 0 hb strategy t 0 (fun _ => flag)=1 ∧
    (RSARevealInverter.inverter A rp bs b 0 [flag]).run (RSABlinderTrial.input (2*rp.primeBits) n 0)=PMF.pure [] := by
  exact Foundations.RSARevealNonunitGap.discrepancy A rp bs n b t strategy flag hn hw hb he
