import Definitions.Def_Foundations_Impl_GenericThresholdDec_SecurityInterface

/-! # Generic threshold decryption with canonical base decryption results

Boneh–Shoup §22.3.1, Attack Game 22.5. The PKE CCA oracle returns the
canonical tagged plaintext or rejection. The old adapter examined the raw
plaintext body and could accept an out-of-domain value erased by that
oracle. Canonicalizing first makes the corrected adapter a postprocessor
of the response that the base challenger actually supplies.
-/
namespace Foundations.GenericThresholdDecC
open SigabaNeo
open GenericThresholdSig (Word)

def canonical (p : PKE.Params) (raw : Word) := PKE.encResult (PKE.decodeResult p raw)
noncomputable def untag (p : PKE.Params) (d raw : Word) := GenericThresholdDec.untag d (canonical p raw)

theorem canonical_idem (p : PKE.Params) (raw : Word) : canonical p (canonical p raw) = canonical p raw := by
  cases raw with
  | nil => rfl
  | cons f m =>
    cases f with
    | false => rfl
    | true =>
      by_cases h : PKE.IsMsg p m <;> simp [canonical,PKE.decodeResult,PKE.encResult,h]

theorem decoded_untag (p : PKE.Params) (d raw : Word) :
    untag p d (PKE.encResult (PKE.decodeResult p raw)) = untag p d raw := by
  exact congrArg (GenericThresholdDec.untag d) (canonical_idem p raw)

theorem honest_untag (p : PKE.Params) (d x : Word) (hm : PKE.IsMsg p (encodeTuple [d,x])) :
    untag p d (true :: encodeTuple [d,x]) = true::x := by
  simpa [untag,canonical,PKE.decodeResult,PKE.encResult,hm] using GenericThresholdDec.SecurityInterface.raw_accept d x

theorem wrong_ad (p : PKE.Params) (d d' x : Word) (hd : d ≠ d') :
    untag p d' (true :: encodeTuple [d,x]) = [] := by
  by_cases hm : PKE.IsMsg p (encodeTuple [d,x]) <;>
    simp [untag,canonical,PKE.decodeResult,PKE.encResult,hm,GenericThresholdDec.untag,StreamCipher.Handler.decodeArgs_two,hd]

/-- The same width bounds every component of every supported sharing on the
specified secret domain. Well-formedness includes the exact number of shares. -/
def FixedWidth (Z : SecretSharing.SecretSpace) (p : SecretSharing.Params) (I : Impl SecretSharing.sig)
    (allowed : Z.Z → Prop) (k : ℕ) : Prop :=
  ∀ m, allowed m → ∀ w ∈ (SecretSharing.share (Z:=Z) p I m).support,
    ∃ xs : List Word, xs.length=p.n ∧ encodeTuple xs=w ∧ ∀ x ∈ xs, x.length=k

theorem component_width {Z : SecretSharing.SecretSpace} {p : SecretSharing.Params} {I : Impl SecretSharing.sig}
    {allowed : Z.Z → Prop} {k : ℕ} (h : FixedWidth Z p I allowed k) {m : Z.Z} (hm : allowed m)
    {w : Word} (hw : w ∈ (SecretSharing.share (Z:=Z) p I m).support) (j : Fin p.n) :
    (Threshold.share p.n w (j+1)).length=k := by
  obtain ⟨xs,hn,rfl,hx⟩ := h m hm w hw
  have hj : j.val < xs.length := by omega
  unfold Threshold.share
  rw [show decodeTuple p.n (encodeTuple xs) = xs from hn ▸ decodeTuple_encodeTuple xs,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj]
  exact hx _ (List.getElem_mem ..)

end Foundations.GenericThresholdDecC
