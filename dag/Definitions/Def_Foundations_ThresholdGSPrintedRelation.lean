import Definitions.Def_Foundations_ThresholdGSROMProofShares

/-! # Witness ordering for the common proof system in §22.3.6
The ciphertext relation in Boneh–Shoup §22.3.6.1 on (u,v,w) checks v=g^β and w=u^β.
The share prover in §22.3.6.2 is invoked with αᵢ and (uᵢ,v,wᵢ), with uᵢ=g^αᵢ
and wᵢ=v^αᵢ. The proof-query game rejects this invocation whenever
v≠uᵢ. Swapping the first two share coordinates makes the invocation valid
for the very same ciphertext relation. -/
namespace Foundations.ThresholdGSPrintedRelation
open SigabaNeo ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

def cipherRelation (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G) :
    SigmaProtocol.Relation where
  X := ZMod q
  Y := G × G × G
  encX := exp
  encY := encodeTriple code
  rel k z := z.2.1=power g k ∧ z.2.2=power z.1 k
  desc := desc

theorem printed_rejected {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g v : G) (k : ZMod q) (different : v ≠ power g k)
    (gen : Word → Word → StateT σ PMF Word) :
    proofPort (cipherRelation desc exp code g) gen
      (encodeTuple [exp k,encodeTriple code (power g k,v,power v k)]) = pure [] := by
  let z := (power g k,v,power v k)
  have bad : ¬Valid (cipherRelation desc exp code g) (exp k) (encodeTriple code z) := by
    rintro ⟨l,t,hw,hy,h⟩
    have ek : l=k := exp.injective hw
    have et : t=z := (encodeTriple code).injective hy
    subst l;subst t
    exact different h.1
  have dec : decodeArgs 2 (encodeTuple [exp k,encodeTriple code z]) = some [exp k,encodeTriple code z] := CPACipher.decodeArgs_encodeTuple [exp k,encodeTriple code z]
  change proofPort _ gen (encodeTuple [exp k,encodeTriple code z])=_
  simp [proofPort,dec,bad]

theorem swapped_valid {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g v : G) (k : ZMod q) (gen : Word → Word → StateT σ PMF Word) :
    proofPort (cipherRelation desc exp code g) gen
      (encodeTuple [exp k,encodeTriple code (v,power g k,power v k)]) =
      gen (exp k) (encodeTriple code (v,power g k,power v k)) :=
  valid_call (cipherRelation desc exp code g) gen k (v,power g k,power v k) ⟨rfl,rfl⟩

/-- A genuine unit-exponent ciphertext and zero sharing already exhibit the issue. -/
theorem encryption_and_share {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g tag : G) (nontrivial : g≠1) (gen : Word → Word → StateT σ PMF Word) :
    let R := cipherRelation desc exp code g
    proofPort R gen (encodeTuple [exp 1,encodeTriple code (tag,g,tag)]) =
      gen (exp 1) (encodeTriple code (tag,g,tag)) ∧
    proofPort R gen (encodeTuple [exp 0,encodeTriple code (1,g,1)])=pure [] := by
  intro R
  have one (u : G) : power u (1 : ZMod q) = u := by
    simp [power,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt]
  have zero (u : G) : power u (0 : ZMod q) = 1 := by simp [power]
  constructor
  · exact valid_call (cipherRelation desc exp code g) gen (1 : ZMod q) (tag,g,tag) ⟨(one g).symm,(one tag).symm⟩
  · simpa [zero,R] using printed_rejected desc exp code g g 0 (by simpa [zero] using nontrivial) gen

end Foundations.ThresholdGSPrintedRelation
