import Definitions.Def_Foundations_GaloisAuthTape

open Foundations
open Cslib SigabaNeo Tape Tape.Prog GlueP GGMHM ElGamalM GaloisConcreteEncoding GaloisConcreteField GaloisSerializedDigest GaloisPolynomial GaloisLengths
open GaloisByteTape (total raw chunks)
open GaloisAuthTape

theorem solution :
    ∃ K : ℕ, K=GGMHM.KM ∧ ∀ (key mask : GaloisBlockQueries.Bits) (x : Input),
        let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine x.ad.length x.ct.length).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]) =
      PMF.pure (PRF.funWord (bits tag)) ∧
       (machine x.ad.length x.ct.length).cost ≤ K*(50000*(total x.ad.length x.ct.length+1))^2 := by
  exact ⟨_,rfl,fun key mask x => ⟨correct key mask x,cost ..⟩⟩
