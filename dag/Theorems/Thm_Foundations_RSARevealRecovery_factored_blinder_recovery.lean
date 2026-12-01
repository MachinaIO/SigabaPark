import Definitions.Def_Foundations_RSARevealRecovery

open Foundations Foundations.RSARevealRecovery SigabaNeo SigabaNeo.Lattices.Algo Foundations.RSATDF

theorem Foundations.RSARevealRecovery.factored_blinder_recovery (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hpos : 0<a) (hl : a<p*q) (hnc : ¬a.Coprime (p*q)) :
    let w:=2*rp.primeBits
    (machine rp bs).M.run (encodeTuple (ws w a (p*q) (x^rp.e%(p*q)) v))=PMF.pure (toBits w x) := by
  sorry
