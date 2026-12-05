import Definitions.Def_Foundations_RSARevealDivisor

open Foundations Foundations.RSARevealDivisor SigabaNeo SigabaNeo.Lattices.Algo RSATDF

theorem solution (rp : RSA.Params) (bs : Finset ℕ) (p q x a : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hpos : 0<a) (hl : a<p*q) (hnc : ¬ a.Coprime (p*q)) :
    let w := 2*rp.primeBits
    let n := p*q
    (machine rp bs).M.run (encodeTuple [toBits w a,toBits w n,toBits w (x^rp.e%n)]) =
      PMF.pure (toBits w x) := by
  exact Foundations.RSARevealDivisor.decode rp bs p q x a ha hg hb hpq hx hpos hl hnc
