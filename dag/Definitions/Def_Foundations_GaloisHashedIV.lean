import Definitions.Def_Foundations_GaloisAuthTape
import Definitions.Def_Foundations_GaloisBlockQueries

/-! The byte-aligned non-96-bit IV branch. Pad the nonce, append a zero
high length half and its 64-bit big-endian byte count, then hash. -/
namespace Foundations.GaloisHashedIV
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField
open GaloisConcreteEncoding GaloisBlockQueries GaloisSerializedDigest
abbrev NonceBytes := {v : List GaloisLengths.Byte // v.length<2^64}
def input (v : NonceBytes) : Input := ⟨[],v.val,by decide,v.property⟩
noncomputable def hashed (key : R) (v : NonceBytes) := digest block.toEmbedding lengthBlock.toEmbedding key (input v)
def short (v : List GaloisLengths.Byte) : GaloisCounter.Nonce :=
  (bigEndian 96).symm (PRF.wordFun 96 (bytes v))
noncomputable def initial (key : R) (v : NonceBytes) : Bits :=
  if v.val.length=12 then wire (GaloisCounter.mask (short v.val)) else bits (hashed key v)

theorem nonce_machine (key : Bits) (v : NonceBytes) (hv : v.val.length≠12) :
    (GaloisAuthTape.machine 0 v.val.length).run
      (encodeTuple [PRF.funWord key,[],bytes v.val,PRF.funWord (bits 0)]) =
      PMF.pure (PRF.funWord (initial (bits.symm key) v)) := by
  have h := GaloisAuthTape.correct key (bits 0) (input v)
  simpa only [initial,hv,ite_false,hashed,input,bytes,List.length_nil,List.flatMap_nil,AddEquiv.symm_apply_apply,add_zero] using h

theorem difference (x y : NonceBytes) (hxy : x ≠ y) (δ : R) :
    prob (uniformOfFintype R) (fun k => hashed k x-hashed k y=δ) ≤
      ((max ((x.val.length+15)/16) ((y.val.length+15)/16)+1 : ℕ) : ℝ)/2^128 := by
  have hn : input x≠input y := fun h => hxy (Subtype.ext (congrArg Input.ct h))
  simpa only [hashed,input,blocks,List.length_nil,zero_add,Nat.reduceDiv] using
    probability block.toEmbedding lengthBlock.toEmbedding card (input x) (input y) hn δ

theorem collision (x y : NonceBytes) (hx : x.val.length≠12) (hy : y.val.length≠12) (hxy : x≠y) :
    prob (uniformOfFintype R) (fun k => initial k x=initial k y) ≤
      ((max ((x.val.length+15)/16) ((y.val.length+15)/16)+1 : ℕ) : ℝ)/2^128 := by
  simpa only [initial,hx,hy,ite_false,bits.injective.eq_iff,sub_eq_zero] using difference x y hxy 0

end Foundations.GaloisHashedIV
