import Definitions.Def_Foundations_Impl_GenericThresholdDec_Authenticate
import Definitions.Def_Foundations_CPACipher

/-! # Oracle interfaces for the AD-only threshold decryption reduction

Attack Game 22.5 pairs equal-length messages. Attack Game 12.1 checks
the lengths of the encoded component messages. The base decryption oracle
also canonicalizes invalid outputs, while the threshold adapter checks
associated data on the raw result. These lemmas isolate both compatibility
conditions for a simulation.
-/
namespace Foundations.GenericThresholdDec.SecurityInterface
open SigabaNeo
open GenericThresholdSig (Word)

theorem component_lengths (d x y : Word) :
    (encodeTuple [d,x]).length = (encodeTuple [d,y]).length ↔ x.length=y.length := by
  simp [GGM.length_encodeTuple']

theorem component_query (p : PKE.Params) (I : Impl PKE.sig) (bit : Bool) (pk d x y : Word)
    (hx : PKE.IsMsg p (encodeTuple [d,x])) (hy : PKE.IsMsg p (encodeTuple [d,y])) :
    PKE.encAnswer p I bit pk (encodeTuple [encodeTuple [d,x],encodeTuple [d,y]]) =
      if x.length=y.length then some (PKE.enc p I pk (if bit then encodeTuple [d,y] else encodeTuple [d,x])) else none := by
  unfold PKE.encAnswer
  rw [StreamCipher.Handler.decodeArgs_two]
  simp [hx,hy,component_lengths]

theorem raw_accept (d x : Word) : untag d (true::encodeTuple [d,x]) = true::x := by
  simp only [untag]
  rw [StreamCipher.Handler.decodeArgs_two]
  simp

theorem no_sanitized_post (p : PKE.Params) (d x : Word) (h : ¬ PKE.IsMsg p (encodeTuple [d,x])) :
    ¬ ∃ post : Word → Word, ∀ raw, post (PKE.encResult (PKE.decodeResult p raw)) = untag d raw := by
  rintro ⟨post,hp⟩
  have a := hp [false]
  have b := hp (true::encodeTuple [d,x])
  rw [raw_accept] at b
  simp [PKE.decodeResult,PKE.encResult,untag] at a
  simp [PKE.decodeResult,PKE.encResult,h,a] at b

/-- With one server, the empty corrupted view is the same for all canonical one-share packets. -/
def one : SecretSharing.Params := ⟨1,1,by decide,by decide⟩

theorem empty_view (x : Word) (L : Finset ℕ) (hL : SecretSharing.IsIndexSet one (one.t-1) L) :
    SecretSharing.restrict one L (encodeTuple [x]) = some [] := by
  have h : L.card=0 := hL.2
  obtain rfl := Finset.card_eq_zero.mp h
  unfold SecretSharing.restrict
  change (decodeArgs 1 (encodeTuple [x])).map _ = _
  rw [show decodeArgs 1 (encodeTuple [x]) = some [x] from CPACipher.decodeArgs_encodeTuple [x]]
  simp

/-- Both possible one-bit messages reconstruct, and reveal identical corrupted
views. Their share lengths differ. -/
theorem different_share_widths :
    ∃ (m₀ m₁ x₀ x₁ : Word) (recover : Word → Word),
      m₀.length=m₁.length ∧ m₀ ≠ m₁ ∧ recover x₀=m₀ ∧ recover x₁=m₁ ∧
      (∀ L, SecretSharing.IsIndexSet one (one.t-1) L →
        SecretSharing.restrict one L (encodeTuple [x₀]) = SecretSharing.restrict one L (encodeTuple [x₁])) ∧
      x₀.length ≠ x₁.length := by
  refine ⟨[false],[true],[],[true],(fun x => [!x.isEmpty]),rfl,by decide,rfl,rfl,?_,by decide⟩
  intro L hL; rw [empty_view _ _ hL,empty_view _ _ hL]

end Foundations.GenericThresholdDec.SecurityInterface
