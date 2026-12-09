import Definitions.Def_Foundations_BonehBoyenSelectiveKDF

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SelectiveKDF
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open scoped ENNReal

theorem solution {α : Type} (P : CP) (H k : ℕ) (I : Impl KDF.sig) (fake : Bool)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P)) (κ : F P)
    (test : Word → Word → PMF Bool)
    (checked : ∀ r s : F P, test (P.val.g2 r.val) (P.val.g2 s.val)=PMF.pure (decide (s=κ*r)))
    (run : Word → Word → Word → PMF α) (out : α) :
    ((KDF.challenge (params P H k) I fake).bind (onTicket test run)) (some out) =
      (P.val.q : ℝ≥0∞)⁻¹ * matched P H k I fake κ run out := by
  apply Foundations.BonehBoyen.SelectiveKDF.mass <;> assumption
