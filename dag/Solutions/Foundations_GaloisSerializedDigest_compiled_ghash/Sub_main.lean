import Definitions.Def_Foundations_GaloisSerializedDigest

open Foundations
open Cslib SigabaNeo GaloisLengths GaloisBlockQueries GaloisConcreteEncoding GaloisPolynomial GaloisConcreteField GaloisBlockEvaluation GaloisByteTape
open Foundations.GaloisSerializedDigest

theorem solution :
    ∃ K : ℕ, K = GGMHM.KM ∧ ∀ (key : BitString 128) (x : Input),
        ((GaloisByteTape.machine 128 x.ad.length x.ct.length).run
      (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct])).map decode =
        PMF.pure (digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x) ∧
    (GaloisByteTape.machine 128 x.ad.length x.ct.length).cost ≤ K*(48000*(total x.ad.length x.ct.length+1))^2 := by
  exact ⟨_,rfl,fun key x => ⟨machine_digest key x,GaloisByteTape.cost ..⟩⟩
