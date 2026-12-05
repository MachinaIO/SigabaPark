import Definitions.Def_Foundations_RSARevealAllResidues

open Foundations Foundations.RSARevealAllResidues SigabaNeo Foundations.RSATDF Foundations.RSA
open scoped ENNReal

theorem solution (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (small : ∀ pq∈RSA.primePairs rp.primeBits rp.e,b<pq.1*pq.2) :
    (machine A rp bs b T ms).solveProb (RSA.rsaInstances rp)=
      (∑' pq, RSA.modLaw rp keys pq * RSAUnitAverage.mean (uniformBelow (pq.1*pq.2))
        (fun x => score A rp bs b T (pq.1*pq.2) x ms)).toReal := by
  exact Foundations.RSARevealAllResidues.advantage A rp bs b T ms ha hg hb keys small
