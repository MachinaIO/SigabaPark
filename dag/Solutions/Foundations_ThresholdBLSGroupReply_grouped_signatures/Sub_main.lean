import Definitions.Def_Foundations_ThresholdBLSGroupReply

open Foundations
open Foundations.ThresholdBLSGroupReply
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear
open ThresholdBLSRowTape ThresholdBLSSelection RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
variable {N : ℕ} (counts : Fin N → ℕ)
variable (P : Certified.Params)

theorem solution {R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
    (mat : Row counts → ThresholdSpanSharing.Form (F P) R) (u r : R) (a h : F P) (v : W) (B : ℕ)
    (hr : (encodeTuple [sign P a h,encode P h]).length≤B)
    (hp : (encodeTuple [pack (k P) (ThresholdBLSEmbedding.slope P (mat ∘ row counts) u),
      pack (k P) (ThresholdBLSEmbedding.offset P (mat ∘ row counts) r),v]).length≤B) :
    (machine counts P B).run (encodeTuple [encodeTuple [sign P a h,encode P h],
      encodeTuple [pack (k P) (ThresholdBLSEmbedding.slope P (mat ∘ row counts) u),
      pack (k P) (ThresholdBLSEmbedding.offset P (mat ∘ row counts) r),v]])=
        PMF.pure (grouped counts fun i => sign P (mat i (a,r+a • u)) h) := by
  apply Foundations.ThresholdBLSGroupReply.accepted <;> assumption
