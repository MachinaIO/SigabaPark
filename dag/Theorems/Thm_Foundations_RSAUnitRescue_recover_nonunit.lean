import Definitions.Def_Foundations_RSAUnitRescue

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Foundations Foundations.RSATDF Foundations.RSAUnitRescue

theorem Foundations.RSAUnitRescue.recover_nonunit (rp : RSA.Params) (bs : Finset ℕ) (p q x : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q) :
    let w := 2*rp.primeBits
    let n := p*q
    let y := x^rp.e%n
    let g := y.gcd n
    let b := decide (g<2)
    (fallback rp bs).M.run (encodeTuple (ws w g n y b)) = PMF.pure (toBits w (if b then 0 else x)) := by
  sorry
