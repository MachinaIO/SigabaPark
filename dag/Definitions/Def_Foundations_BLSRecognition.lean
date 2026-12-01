import Definitions.Def_Foundations_LamportTapeHandler
import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_BLSKeyEncoding

/-! # Costed image and subgroup recognition on BLS wire words -/
namespace Foundations.BLSRecognition
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSAggregateROM
open SigabaNeo.Tape SigabaNeo.Tape.Prog LamportTapeHandler GlueP ElGamalM GGMHM

def answer (b : Bool) : Word := if b then [true] else []

open Classical in
/-- The machine sees the raw input including malformed words of arbitrary length.
Its actual cost is the cost parameter for image validation. -/
structure Recognizer (accepted : Word → Prop) where
  machine : Machine
  law : ∀ w, machine.run w = PMF.pure (answer (decide (accepted w)))

abbrev Message {I : Type} (code : I ↪ Word) := Recognizer (fun w => ∃ i,code i = w)
abbrev Subgroup (P : Certified.Params) := Recognizer (fun w => w ∈ keys P)

def fixedCode (n : ℕ) : (Fin n → Bool) ↪ Word where
  toFun := List.ofFn
  inj' := List.ofFn_injective

theorem fixed_image (n : ℕ) (w : Word) : (∃ i,fixedCode n i = w) ↔ w.length=n := by
  constructor
  · rintro ⟨i,rfl⟩; exact List.length_ofFn
  · intro h
    subst n
    exact ⟨w.get,List.ofFn_get w⟩

def body (n : ℕ) : Prog 42 :=
  .prim (.copy 9 0) ⨾ exactLen (.prim (.cons 41 true)) n

theorem flags (n : ℕ) : (body n).LoopFree ∧ (body n).CoinFree :=
  ⟨⟨trivial,lf_exact (P := .prim (.cons 41 true)) trivial n⟩,EtMR.cf_seq2 rfl (cf_exact (P := .prim (.cons 41 true)) rfl n)⟩

noncomputable def fixedMachine (n : ℕ) := boundedM (body n) n

theorem fixed_run (n : ℕ) (w : Word) :
    (fixedMachine n).run w = PMF.pure (answer (decide (w.length=n))) := by
  rw [fixedMachine,run_boundedM _ (flags n).1 (flags n).2,body,run_seq,run_prim,run_exactLen]
  have h : (w.take (n+1)).length=n ↔ w.length=n := by simp only [List.length_take]; omega
  simp [inputStore,Prim.apply,Function.update_apply,h,answer,run_prim]
  by_cases hw : w.length = n <;> split <;> simp_all [Function.update_apply] <;> omega

noncomputable def fixed (n : ℕ) : Message (fixedCode n) where
  machine := fixedMachine n
  law w := by classical
              rw [fixed_run]
              by_cases h : w.length=n <;> simp [fixed_image,h]

theorem cost (n : ℕ) : (fixed n).machine.cost ≤
    (KM+6*3^42*65*241)*(4*n+6)^2 := by
  change (boundedM (body n) n).cost ≤ _
  apply (cost_boundedM_le _ (flags n).1 n).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [body,pcount,count_exact];omega

theorem message_run {I : Type} (code : I ↪ Word) (R : Message code) (w : Word) :
    R.machine.run w = PMF.pure (answer (decodeBy code w).isSome) := by
  classical
  rw [R.law]
  by_cases h : ∃ i,code i=w <;> simp [decodeBy,h]

theorem key_run (P : Certified.Params) (R : Subgroup P) (w : Word) :
    R.machine.run w = PMF.pure (answer (readKey P w).isSome) := by
  classical
  rw [R.law]
  by_cases h : w ∈ keys P <;> simp [readKey,h]

end Foundations.BLSRecognition
