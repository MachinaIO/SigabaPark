import Definitions.Def_Foundations_CramerShoup_Select
import Definitions.Def_Foundations_CramerShoup_Canonical

/-! # Saved-state exponentiation instructions for decryption -/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog

variable (C : CramerShoup.Comp)

def residue (x : List Bool) := x.length = C.P.width ∧ val x < C.P.p
def powerWord (s b e : List Bool) := toBits C.P.width (val s * val b ^ val e % C.P.p)

theorem residue_power (hv : C.P.Valid) (s b e : List Bool) : residue C (powerWord C s b e) := by
  have h := Nat.mod_lt (val s * val b ^ val e) (p_pos hv)
  exact ⟨length_toBits _ _, by unfold powerWord; rw [ModArith.toBits_lt_val (h.trans (DHM.DHImpl.valid_facts hv).2.2.2)]; exact h⟩

theorem residue_canon (hv : C.P.Valid) (x : List Bool) : residue C (canon C x) :=
  ⟨canon_length C _,by rw [canon_val C hv]; exact Nat.mod_lt _ (p_pos hv)⟩

theorem residue_elt (hv : C.P.Valid) (i : ℕ) : residue C (C.P.elt i) :=
  ⟨length_elt _,by rw [val_elt hv]; exact Nat.mod_lt _ (p_pos hv)⟩

theorem powerWord_elt (hv : C.P.Valid) (s b : ℕ) (e : List Bool) :
    powerWord C (C.P.elt s) (C.P.elt b) e = C.P.elt (s+b*val e) := by
  rw [powerWord,val_elt hv,val_elt hv,← Nat.mul_mod_mod,pow_elt hv,mul_elt hv,
    Nat.add_mod_mod,elt_eq_toBits,g_pow_mod_q hv]

structure Instruction where
  seed : Operand
  base : Operand
  exponent : Operand

namespace Instruction
variable (i : Instruction)

def apply (xs : List (List Bool)) :=
  powerWord C (operand i.seed xs) (operand i.base xs) (operand i.exponent xs) :: xs

def Valid (xs : List (List Bool)) : Prop :=
  Select.Good xs (Nb C) i.seed ∧ Select.Good xs (Nb C) i.base ∧
  Select.Good xs (Nb C) i.exponent ∧ residue C (operand i.seed xs) ∧
  residue C (operand i.base xs) ∧ (operand i.exponent xs).length ≤ 16*Sz C

noncomputable def machine := ((operands C i.seed i.base i.exponent).machine C).andThenLin (groupM C)

theorem fits {xs : List (List Bool)} (hs : Fits C xs) : Fits C (i.apply C xs) := by
  apply fits_cons C _ hs
  simp only [powerWord,length_toBits]; have := width_le_Sz C; omega

theorem run_machine (hv : C.P.Valid) (xs : List (List Bool)) (hs : Fits C xs) (hl : xs.length ≤ 61)
    (hi : i.Valid C xs) :
    (i.machine C).run (encodeTuple xs) = PMF.pure (encodeTuple (i.apply C xs)) := by
  obtain ⟨h1,h2,h3,⟨hw1,hv1⟩,⟨hw2,hv2⟩,hw3⟩ := hi
  rw [machine,Machine.run_andThenLin, run_operands C _ _ _ _ hs (by omega) h1 h2 h3,PMF.pure_bind]
  have hw := width_le_Sz C
  apply run_groupM C hv (operand i.seed xs) (operand i.base xs) (operand i.exponent xs) (encodeTuple xs) hw1 hw2 hv1 hv2 (by unfold Nb; omega)
  apply fits_input C (xs := operand i.seed xs :: operand i.base xs :: operand i.exponent xs :: xs)
  · exact fits_cons C (by omega) (fits_cons C (by omega) (fits_cons C hw3 hs))
  · simp; omega

def light : Prop := Select.opWeight i.seed + Select.opWeight i.base + Select.opWeight i.exponent + 128 ≤ 1000

theorem bounded (ins : CramerShoup.Comp → Instruction) (h : ∀ C, (ins C).light) :
    Bounded (fun C _ => (ins C).machine C) := by
  apply Bounded.seq _ bounded_group
  refine ⟨KMX,4,fun C t => Route.cost C t _ ?_⟩
  simpa only [operands,Route.seq,Select.weight_one,saveTail,light,Nat.add_assoc] using h C

theorem deterministic : (i.machine C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (deterministic_groupM C)

end Instruction
end Foundations.CSM
