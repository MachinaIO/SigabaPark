import Definitions.Def_Foundations_RSAFDHDynamicRecovery

open Foundations RSAFDHDynamicRecovery
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot RSATDF RSARevealRecovery
open Foundations.RSAFDHDynamicRecovery

/-- The same checked gcd-dispatch machine recovers the RSA challenge from a positive marked blinder and a valid candidate for arbitrary residue challenges, including nonunits. -/
theorem solution {n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (eq : n=p*q)
    (hx : x<n) (hp : 0<a) (hal : a<n) (hv : v<n)
    (masked : (v:ZMod n)^rp.e=(a:ZMod n)^rp.e*(x:ZMod n)^rp.e) :
    (RSARevealRecovery.machine rp bs).M.run
      (encodeTuple (ws (2*rp.primeBits) a n (x^rp.e%n) v))=PMF.pure (toBits (2*rp.primeBits) x) := by
  exact RSAFDHDynamicRecovery.recover rp bs p q x a v ha hg hb hpq eq hx hp hal hv masked
