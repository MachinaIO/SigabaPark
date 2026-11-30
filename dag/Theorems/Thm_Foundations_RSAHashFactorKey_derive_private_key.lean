import Definitions.Def_Foundations_Impl_RSAHashFactorKey

open SigabaNeo SigabaNeo.Lattices.Algo Foundations Foundations.RSATDF Foundations.RSATDF.MachCommon Foundations.RSAHashFactorKey

theorem Foundations.RSAHashFactorKey.derive_private_key (rp : RSA.Params) (bs : Finset ℕ) (p q : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ b∈bs,b<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) :
    let l := rp.primeBits
    let W := dWidth rp
    let d := (RSAHashSetupMachine.cfg rp bs).dOf W rp.e (p,q)
    (machine rp bs).run (toBits l p ++ toBits l q) =
       PMF.pure (encodeTuple [toBits (2*l) (p*q),toBits (2*l) (p*q) ++ toBits W d]) ∧
         rp.e*d%((p-1)*(q-1))=1 := by
  sorry
