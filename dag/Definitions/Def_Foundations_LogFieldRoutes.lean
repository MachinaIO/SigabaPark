import Definitions.Def_Foundations_LogFieldCorrect

/-! # Framing and checking discrete-log solver transcripts
Theorem 10.2. Carry the shifted challenge and fair offset around the
average-case solver. The verifier checks its candidate before the scalar
subtraction stage. A rejected response produces the empty failure word.
-/
set_option maxRecDepth 8192
namespace Foundations.LogFieldRoutes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM ShamirRoot LogFieldShift LogFieldCorrect SchnorrM.SchnorrImpl
def room (P : ZP) (T : ℕ) := 64*(P.width+Sw P+T+(pw P (par 0)).length+3)

def copyInputP (P : ZP) (T : ℕ) : Prog 42 := .prim (.copy 3 1) ⨾ frmL 41 (room P T) [1,3,2]
theorem copyInput_flags (P : ZP) (T : ℕ) : (copyInputP P T).LoopFree ∧ (copyInputP P T).CoinFree := by
  have hf (dst : Fin 42) (ts : List (Fin 42)) := cf_frmL dst (room P T) ts
  have hp (dst : Fin 42) (w : Wd) := coinFree_putW dst w
  simp only [Prog.CoinFree] at *
  simp [copyInputP,Prog.LoopFree,Prog.coinFreeB,lf_frmL,loopFree_putW,hf,hp]
noncomputable def copyInput (P : ZP) (T : ℕ) : Stage :=
  ⟨parseM [1,2] (copyInputP P T) (room P T) (room P T), KM*(200*room P T+200)^2,by
    apply (cost_parseM_le _ (copyInput_flags P T).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [copyInputP,pcount,pcount_frmL,pcount_putW,room,length_sc,length_grp];omega⟩
theorem copyInput_run (P : ZP) (T : ℕ) (u : Wd) (s : Wd) (hu : u.length ≤ P.width) (hs : s.length ≤ T) :
    (copyInput P T).M.run (encodeTuple [u,s]) = PMF.pure (encodeTuple [u,u,s]) := by
  rw [copyInput,run_parseM _ (by unfold Reserved;decide) _ (copyInput_flags ..).1 (copyInput_flags ..).2 _ _
    [u,s] rfl (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega) (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega)]
  
  simp only [copyInputP,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL 41 _ [1,3,2] _ (by decide) (by decide) (by simp [room,ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil,length_sc,length_grp,Function.update_apply];omega)]
  simp [ld,updApp,clrL,Function.update_apply]

def checkInputP (P : ZP) (T : ℕ) : Prog 42 := putW 4 (pw P (par 0)) ⨾ putW 5 (Schnorr.grp P 1) ⨾ .prim (.copy 7 1) ⨾ frmL 8 (room P T) [4,5,2,6,1] ⨾ frmL 41 (room P T) [8,7,3]
theorem checkInput_flags (P : ZP) (T : ℕ) : (checkInputP P T).LoopFree ∧ (checkInputP P T).CoinFree := by
  have hf (dst : Fin 42) (ts : List (Fin 42)) := cf_frmL dst (room P T) ts
  have hp (dst : Fin 42) (w : Wd) := coinFree_putW dst w
  simp only [Prog.CoinFree] at *
  simp [checkInputP,Prog.LoopFree,Prog.coinFreeB,lf_frmL,loopFree_putW,hf,hp]
noncomputable def checkInput (P : ZP) (T : ℕ) : Stage :=
  ⟨parseM [1,2,3] (checkInputP P T) (room P T) (room P T), KM*(200*room P T+200)^2,by
    apply (cost_parseM_le _ (checkInput_flags P T).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [checkInputP,pcount,pcount_frmL,pcount_putW,room,length_sc,length_grp];omega⟩
theorem checkInput_run (P : ZP) (T : ℕ) (z : Wd) (u : Wd) (s : Wd) (hz : z.length ≤ Sw P) (hu : u.length ≤ P.width) (hs : s.length ≤ T) :
    (checkInput P T).M.run (encodeTuple [z,u,s]) = PMF.pure (encodeTuple [checkArg P u z,z,s]) := by
  rw [checkInput,run_parseM _ (by unfold Reserved;decide) _ (checkInput_flags ..).1 (checkInput_flags ..).2 _ _
    [z,u,s] rfl (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega) (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega)]
  
  simp only [checkInputP,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 8 _ [4,5,2,6,1] _ (by decide) (by decide) (by simp [room,ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil,length_sc,length_grp,Function.update_apply];omega)]
  rw [run_frmL 41 _ [8,7,3] _ (by decide) (by decide) (by simp [room,ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil,length_sc,length_grp,Function.update_apply];omega)]
  simp [checkArg ,ld,updApp,clrL,Function.update_apply]

def correctInputP (P : ZP) (T : ℕ) : Prog 42 := (.ifBit 1 (.prim (.copy 4 2)) (putW 4 (Schnorr.sc P 0))) ⨾ frmL 5 (room P T) [4,3] ⨾ frmL 41 (room P T) [5,1]
theorem correctInput_flags (P : ZP) (T : ℕ) : (correctInputP P T).LoopFree ∧ (correctInputP P T).CoinFree := by
  have hf (dst : Fin 42) (ts : List (Fin 42)) := cf_frmL dst (room P T) ts
  have hp (dst : Fin 42) (w : Wd) := coinFree_putW dst w
  simp only [Prog.CoinFree] at *
  simp [correctInputP,Prog.LoopFree,Prog.coinFreeB,lf_frmL,loopFree_putW,hf,hp]
noncomputable def correctInput (P : ZP) (T : ℕ) : Stage :=
  ⟨parseM [1,2,3] (correctInputP P T) (room P T) (room P T), KM*(200*room P T+200)^2,by
    apply (cost_parseM_le _ (correctInput_flags P T).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [correctInputP,pcount,pcount_frmL,pcount_putW,room,length_sc,length_grp];omega⟩
theorem correctInput_run (P : ZP) (T : ℕ) (z : Wd) (s : Wd) (b : Bool) (hz : z.length ≤ Sw P) (hs : s.length ≤ T) :
    (correctInput P T).M.run (encodeTuple [[b],z,s]) = PMF.pure (encodeTuple [encodeTuple [if b then z else Schnorr.sc P 0,s],[b]]) := by
  rw [correctInput,run_parseM _ (by unfold Reserved;decide) _ (correctInput_flags ..).1 (correctInput_flags ..).2 _ _
    [[b],z,s] rfl (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega) (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega)]
  cases b <;> (
  simp only [correctInputP,run_seq,run_putW,run_prim,Prim.apply,run_ifBit,ld,updApp,hd]
  rw [run_frmL_full 5 _ [4,3] _ (by decide) (by decide) (by simp [room,ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil,length_sc,length_grp,Function.update_apply];omega)]
  rw [run_frmL 41 _ [5,1] _ (by decide) (by decide) (by simp [room,ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil,length_sc,length_grp,Function.update_apply];omega)]
  simp [ld,updApp,clrL,Function.update_apply])

def releaseP (P : ZP) (T : ℕ) : Prog 42 := .ifBit 2 (.prim (.copy 41 1)) (.prim (.clear 41))
theorem release_flags (P : ZP) (T : ℕ) : (releaseP P T).LoopFree ∧ (releaseP P T).CoinFree := by
  have hf (dst : Fin 42) (ts : List (Fin 42)) := cf_frmL dst (room P T) ts
  have hp (dst : Fin 42) (w : Wd) := coinFree_putW dst w
  simp only [Prog.CoinFree] at *
  simp [releaseP,Prog.LoopFree,Prog.coinFreeB,lf_frmL,loopFree_putW,hf,hp]
noncomputable def release (P : ZP) (T : ℕ) : Stage :=
  ⟨parseM [1,2] (releaseP P T) (room P T) (room P T), KM*(200*room P T+200)^2,by
    apply (cost_parseM_le _ (release_flags P T).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [releaseP,pcount,pcount_frmL,pcount_putW,room,length_sc,length_grp];omega⟩
theorem release_run (P : ZP) (T : ℕ) (r : Wd) (b : Bool) (hr : r.length ≤ Sw P) :
    (release P T).M.run (encodeTuple [r,[b]]) = PMF.pure (if b then r else []) := by
  rw [release,run_parseM _ (by unfold Reserved;decide) _ (release_flags ..).1 (release_flags ..).2 _ _
    [r,[b]] rfl (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega) (by simp_all [room,encodeTuple_cons,encodeTuple_nil,length_grp,length_sc]; omega)]
  cases b <;> (
  simp only [releaseP,run_seq,run_putW,run_prim,Prim.apply,run_ifBit,ld,updApp,hd]
  simp [ld,updApp,clrL,Function.update_apply])

end Foundations.LogFieldRoutes
