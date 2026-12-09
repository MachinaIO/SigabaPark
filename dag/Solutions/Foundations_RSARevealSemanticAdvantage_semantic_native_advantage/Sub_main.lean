import Definitions.Def_Foundations_RSARevealSemanticAdvantage

open Foundations Foundations.RSARevealSemanticAdvantage SigabaNeo SigabaNeo.Lattices.Algo Cslib Foundations.RSATDF

theorem solution {N : ℕ} (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T t : ℕ) (S : Driver N) (m : Fin N → Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (base : ∀ a∈bs,a<2^(2*rp.primeBits))
    (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty) (small : ∀ pq∈RSA.primePairs rp.primeBits rp.e,b<pq.1*pq.2)
    (client : ∀ pq∈RSA.primePairs rp.primeBits rp.e,∀ [NeZero (pq.1*pq.2)], RSARevealTypedClient.Implements A (2*rp.primeBits) t (S (pq.1*pq.2))) :
    (RSARevealAllResidues.machine A rp bs b T (List.ofFn m)).solveProb (RSA.rsaInstances rp)=
      (∑' pq,RSA.modLaw rp keys pq*RSAUnitAverage.mean (RSA.uniformBelow (pq.1*pq.2)) (gain rp bs b T t S m (pq.1*pq.2))).toReal := by
  exact Foundations.RSARevealSemanticAdvantage.advantage A rp bs b T t S m ha hg base keys small client
