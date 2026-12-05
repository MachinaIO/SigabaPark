import Definitions.Def_Foundations_Impl_RSAHashSetupMachine

open SigabaNeo SigabaNeo.Lattices.Algo Cslib Foundations Foundations.RSATDF Foundations.RSAHashBridge Foundations.RSAHashSetupMachine Foundations.RSAHashReduction

theorem solution (rp : RSA.Params) (bases : Finset ℕ) (T : ℕ) (fb : ℕ × ℕ)
    (hb : MRBasesNZ rp.primeBits bases) (hlt : ∀ b∈bases,b<2^(2*rp.primeBits))
    (ha : RSA.Admissible rp) (hfb : fb∈RSA.primePairs rp.primeBits rp.e) (x : List Bool) :
    (machine rp bases T fb).run x = (publicSampler rp T fb).map (fun z => encodeTuple [key rp z.1 z.2]) := by
  exact law rp bases T fb hb hlt ha hfb x
