import Definitions.Def_Foundations_GaloisShortTape

open Foundations
open Cslib SigabaNeo Tape Tape.Prog GaloisBlockQueries GaloisLengths GaloisConcreteEncoding GaloisSerializedDigest GaloisConcreteField GaloisPrefixBound GlueP ElGamalM
open Foundations.GaloisShortTape

theorem solution :
    ∃ K : ℕ, K = 500000*GGMHM.KM*(GGMHM.KM+6*3^42*65*241) ∧
    ∀ (t u : ℕ) (hw : t+u=128) (key mask : Bits) (x : Input),
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (GaloisShortTape.machine x.ad.length x.ct.length t).run
      (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]) =
      PMF.pure (PRF.funWord (tagPrefix t u hw tag)) ∧
    (GaloisShortTape.machine x.ad.length x.ct.length t).cost ≤ K*(50000*(GaloisByteTape.total x.ad.length x.ct.length+1))^2*(4*(t+1))^2 := by
  obtain ⟨K,eq,bound⟩ := GaloisShortTape.resource
  exact ⟨K,eq,fun t u hw key mask x => ⟨GaloisShortTape.correct t u hw key mask x,bound ..⟩⟩
