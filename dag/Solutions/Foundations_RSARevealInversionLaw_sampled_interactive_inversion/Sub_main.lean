import Definitions.Def_Foundations_RSARevealInversionLaw

open Foundations Foundations.RSARevealInversionLaw SigabaNeo Foundations.RSARevealInverter

theorem solution (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hy : y<n) (hb : b<n) :
    (inverter A rp bs b T ms).run (RSABlinderTrial.input (2*rp.primeBits) n y)=experiment A rp bs b T n y ms := by
  exact Foundations.RSARevealInversionLaw.whole A rp bs b T n y ms hn hw hy hb
