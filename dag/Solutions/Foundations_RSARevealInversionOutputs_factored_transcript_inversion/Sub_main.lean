import Definitions.Def_Foundations_RSARevealInversionOutputs

open Foundations Foundations.RSARevealInversionOutputs SigabaNeo SigabaNeo.Lattices.Algo Foundations.RSATDF

theorem solution (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hpos : 0<a) (hlt : a<p*q) (nc : ¬a.Coprime (p*q)) (pre suf : List ℕ) (l r : List Bool)
    (hl : pre.length=l.length) (hr : suf.length=r.length) :
    let w:=2*rp.primeBits
    (RSARevealSelectedRecovery.machine rp bs (l++true::r)).run
      (stream w (p*q) (x^rp.e%(p*q)) a v pre suf)=PMF.pure (toBits w x) := by
  exact Foundations.RSARevealInversionOutputs.onNonunit rp bs p q x a v ha hg hb hpq hx hpos hlt nc pre suf l r hl hr
