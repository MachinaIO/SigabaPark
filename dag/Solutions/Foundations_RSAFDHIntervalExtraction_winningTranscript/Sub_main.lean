import Definitions.Def_Foundations_RSAFDHIntervalExtraction

open Foundations SigabaNeo SigabaNeo.Lattices.Algo Cslib RSATDF

/-- Every winning interval-reveal output, including the nonunit blinder branch, causes the compiled native recovery machine to return the exact RSA challenge root. -/
theorem solution {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (pq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (eq : n=p*q)
    (hx : x<n) (apos : 0<a) (hal : a<n) (hv : v<n)
    (wins : (RSARevealResidues.remove rp.e ((x:ZMod n)^rp.e) (a:ZMod n) (v:ZMod n))^rp.e=(x:ZMod n)^rp.e) :
    (RSARevealRecovery.machine rp bs).M.run
      (encodeTuple (RSARevealRecovery.ws (2*rp.primeBits) a n (x^rp.e%n) v))=
        PMF.pure (toBits (2*rp.primeBits) x) := by
  exact RSAFDHIntervalExtraction.winning rp bs p q x a v ha hg hb pq eq hx apos hal hv wins
