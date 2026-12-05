import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_FiatShamirROMComputational

/-! # Tape assembly for the transcript returned by the computational-HVZK oracle
The input contains the statement label and a single encoded conversation. The output
contains the public proof, the framed random-oracle address, and its programmed value.
Empty and variable-width word fields use the same parser. -/
namespace Foundations.FSPostTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGMHM GlueP ROM
open FiatShamirROMProgramming

def room (n : ℕ) := 32*(n+1)

def program (n : ℕ) : Prog 42 :=
  rdL 2 39 (room n) [3,4,5] ⨾ .prim (.copy 6 3) ⨾ frmL 7 (room n) [3,5] ⨾
    frmL 8 (room n) [1,6] ⨾ frmL 41 (room n) [7,8,4]

theorem shape (n : ℕ) : (program n).LoopFree ∧ (program n).CoinFree := by
  have hf (d : Fin 42) (ts : List (Fin 42)) := cf_frmL d (room n) ts
  have hr := cf_rdL (2 : Fin 42) 39 (room n) [3,4,5]
  simp only [CoinFree] at *
  simp [program,LoopFree,coinFreeB,lf_frmL,lf_rdL,hf,hr]

noncomputable def machine (n : ℕ) := parseM [1,2] (program n) (room n) (room n)

theorem law (n : ℕ) (y t c z : Word) (hy : y.length ≤ n) (ht : t.length ≤ n)
    (hc : c.length ≤ n) (hz : z.length ≤ n) :
    (machine n).run (encodeTuple [y,encodeTuple [t,c,z]]) =
    PMF.pure (encodeTuple [encodeTuple [t,z],coordinate y t,c]) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro v hv; simp at hv; rcases hv with rfl|rfl <;> simp [encodeTuple_cons,encodeTuple_nil,length_frame,room] <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,room]; omega)]
  congr 1
  simp only [program,run_seq]
  rw [run_rdL (by decide) (room n) [3,4,5] [t,c,z] [] _ rfl (by decide) (by decide)
    (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> simp [room] <;> omega)
    (by simp [ld,updApp,Function.update_apply]) (by simp [ld,updApp,Function.update_apply])]
  rw [run_prim]
  rw [run_frmL_full 7 (room n) [3,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [room,ld,updApp,Prim.apply,Function.update_apply] <;> omega)]
  rw [run_frmL_full 8 (room n) [1,6] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [room,ld,updApp,clrL,Prim.apply,Function.update_apply] <;> omega)]
  rw [run_frmL_full 41 (room n) [7,8,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [room,ld,updApp,clrL,Prim.apply,Function.update_apply,encodeTuple_cons,encodeTuple_nil,length_frame] <;> omega)]
  simp [coordinate,ld,updApp,clrL,Prim.apply,Function.update_apply]

theorem cost (n : ℕ) : (machine n).cost ≤ KM*(100*room n+100)^2 := by
  apply (cost_parseM_le _ (shape n).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [program,pcount,pcount_frmL,pcount_rdL]; omega

end Foundations.FSPostTape
