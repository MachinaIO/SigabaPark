import Definitions.Def_Foundations_RSARevealTranscriptAdvantage

open Foundations Foundations.RSARevealTranscriptAdvantage SigabaNeo SigabaNeo.Lattices.Algo Foundations.RSATDF

theorem solution (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T p q x : ℕ) [NeZero (p*q)] (ms : List Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hn : 1<p*q) (hw : p*q<2^(2*rp.primeBits)) (small : b<p*q) :
    mass A rp b T (p*q) x ms ≤
      ((RSARevealInverter.inverter A rp bs b T ms).run
        (RSABlinderTrial.input (2*rp.primeBits) (p*q) (x^rp.e%(p*q)))) (toBits (2*rp.primeBits) x) := by
  exact Foundations.RSARevealTranscriptAdvantage.lower A rp bs b T p q x ms ha hg hb hpq hx hn hw small
