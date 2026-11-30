import Definitions.Def_Foundations_CHKTranscript

/-! # The single-challenge CCA game hop with a strong one-time signature
A complete random tape fixes the IBE and signing instances and adversarial
coins. An independent fair bit selects the encrypted challenge message. -/
namespace Foundations.CHKTranscript
open Cslib
variable {I C S M K R : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S]
structure Tape (I C S M K : Type) where
  vk : I
  verify : I → C → S → Bool
  extract : I → K
  dec : K → C → Option M
  enc : I → M → C
  sign : C → S
  adversary : Script I C S M (Choose I C S M)

def out (t : Tape I C S M K) (b : Bool) (simulate : Bool) :=
  play t.vk t.enc t.sign b t.adversary
    (if simulate then fun _ => simDec t.vk t.verify t.dec (fun i _ => t.extract i)
     else realDec t.vk t.verify t.extract t.dec)

def forged (t : Tape I C S M K) (b : Bool) :=
  match witness t.vk t.verify t.extract t.dec t.enc t.sign b t.adversary with
  | none => false
  | some (signed,e) => validNew t.vk t.verify signed e

def won (t : Tape I C S M K) (b sim : Bool) : ℝ := if out t b sim = b then 1 else 0
def loss (t : Tape I C S M K) (b : Bool) : ℝ := if forged t b then 1 else 0

theorem gap (t : Tape I C S M K) (b : Bool) : |won t b false - won t b true| ≤ loss t b := by
  by_cases h : out t b false = out t b true
  · simp [won,h,loss]; split <;> norm_num
  · obtain ⟨s,e,he,hw⟩ := reduction t.vk t.verify t.extract t.dec t.enc t.sign b t.adversary h
    have hf : forged t b = true := by simp [forged,he,hw]
    simp only [won,loss,hf,ite_true]
    split <;> split <;> norm_num

variable [Fintype R] [Nonempty R]
noncomputable def success (T : R → Tape I C S M K) (s : Bool) :=
  (∑ r : R, ∑ b : Bool, won (T r) b s) / ((Fintype.card R : ℝ)*2)
noncomputable def otsSuccess (T : R → Tape I C S M K) :=
  (∑ r : R, ∑ b : Bool, loss (T r) b) / ((Fintype.card R : ℝ)*2)

theorem cca (T : R → Tape I C S M K) :
    |success T false - 1/2| ≤ |success T true - 1/2| + otsSuccess T := by
  have h : |success T false - success T true| ≤ otsSuccess T := by
    unfold success otsSuccess
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0 : ℝ) < Fintype.card R * 2),← Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => gap (T r) b)
  calc _ ≤ |success T false-success T true| + |success T true-1/2| := abs_sub_le _ _ _
       _ ≤ _ := by linarith
end Foundations.CHKTranscript
