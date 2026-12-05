import Definitions.Def_Foundations_Impl_RSAHashGCD

namespace Foundations.RSAHashDifference
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open NumberKit RSATDF.Gen

def op (less : Bool) : Prog 11 := if less then ltP else subP
def code (less : Bool) (W : ℕ) := moveN (2:Fin 11) 3 W ⨾ op less
noncomputable def machine (less : Bool) (W : ℕ) := (XProg.prog (code less W)).toMachineB 3 0 (2*W)

theorem run_machine (less : Bool) (W a b : ℕ) (hw : 0<W) (ha : a<2^W) (hb : b<2^W)
    (hs : less=false → b≤a) :
    (machine less W).run (toBits W a ++ toBits W b) =
      PMF.pure (if less then [decide (a<b)] else toBits W (a-b)) := by
  have wf : (code less W).WF := ⟨wf_moveN ..,by cases less <;> exact wf_of_wfB (by decide)⟩
  have cf : (code less W).CoinFree := Bool.and_eq_true_iff.mpr ⟨coinFree_moveN ..,by cases less <;> rfl⟩
  rw [machine,XProg.run_toMachineB (.prog (code less W)) wf,XProg.law_eq_run_flat_cf (.prog (code less W)) cf,
    PMF.pure_map,List.take_of_length_le (by simp;omega)]
  apply congrArg PMF.pure
  change run (code less W) _ 0 = _
  rw [code,run_seq,run_moveN (by decide : (2:Fin 11)≠3)]
  have t : (toBits W a ++ toBits W b).take W=toBits W a := by simpa using List.take_append_length (l₁:=toBits W a) (l₂:=toBits W b)
  have d : (toBits W a ++ toBits W b).drop W=toBits W b := by simpa using List.drop_append_length (l₁:=toBits W a) (l₂:=toBits W b)
  simp (config:={decide:=true}) only [inputStore,Function.update_self,Function.update_of_ne,ne_eq,not_false_eq_true,List.nil_append,t,d]
  let s := Function.update (Function.update (Function.update (fun _ : Fin 11 => ([]:List Bool)) 3 (toBits W a ++ toBits W b)) 2 (toBits W a)) 3 (toBits W b)
  change run (op less) s 0=_
  have cl : Clean11 s := by
    refine ⟨by simp [s],fun j hj => ?_⟩
    have h2 : j≠2 := by rintro rfl; change 4≤2 at hj;omega
    have h3 : j≠3 := by rintro rfl; change 4≤3 at hj;omega
    simp [s,h2,h3]
  have h2 : s 2=toBits W a := by simp [s]
  have h3 : s 3=toBits W b := by simp [s]
  have hl : (s 2).length=(s 3).length := by simp [h2,h3]
  cases less with
  | true =>
    rw [op,if_pos rfl,run_ltP s cl hl (by rw [h2];intro h;have := congrArg List.length h;simp at this;omega)]
    simp [h2,h3,ModArith.toBits_lt_val ha,ModArith.toBits_lt_val hb]
  | false =>
    rw [op,if_neg (by decide),run_subP s cl hl,Function.update_self]
    apply RSATDF.InvModP.word_eq (by simp [length_subW,h2])
    simpa [h2,h3,ModArith.toBits_lt_val ha,ModArith.toBits_lt_val hb] using
      ModArith.val_subW_of_le hl (by simp [h2,h3,ModArith.toBits_lt_val ha,ModArith.toBits_lt_val hb,hs rfl])

def bound (less : Bool) (W : ℕ) :=
  let A := 2*W+1
  let D := 2*A
  let S := 60*A+(op less).size+2*W+5
  (2*A+2)+A*(2*D+5)+tbC (op less)*(D+1)^tbD (op less)+(2*D+2)+6*S*3^11*(48+S)

theorem cost (less : Bool) (W : ℕ) : (machine less W).cost ≤ bound less W := by
  let A := 2*W+1
  let D := 2*A
  let S := 60*A+(op less).size+2*W+5
  let pre := moveN (2:Fin 11) 3 W
  have lf : pre.LoopFree := lf_moveN' ..
  have pc : pre.pcount=A := pcount_moveN' ..
  have ng : (op less).NoGrow := by cases less <;> rfl
  have ll : lenBound pre A ≤ D := by have := lenBound_le_pcount _ lf A;rw [pc] at this;dsimp [D];omega
  have tl := timeBound_le_pcount _ lf A
  rw [pc] at tl
  have tc : timeBound (code less W) A ≤ A*(2*D+5)+tbC (op less)*(D+1)^tbD (op less) := by
    change timeBound pre A + timeBound _ (lenBound pre A) ≤ _
    apply Nat.add_le_add (tl.trans (by gcongr <;> dsimp [D] <;> omega))
    exact (timeBound_le _ ng _).trans (by gcongr)
  have lc : lenBound (code less W) A ≤ D := by change lenBound (op less) (lenBound pre A) ≤ _; rw [lenBound_eq _ ng];exact ll
  have hin : ∀ i, inputBound (3:Fin 11) A i ≤ A := by intro i;simp [inputBound,Function.update_apply];split <;> omega
  obtain ⟨ht,ho⟩ := Kit.xubp_prog (ubp_global (code less W) A) _ hin
  have tm : (machine less W).time ≤ (2*A+2)+A*(2*D+5)+tbC (op less)*(D+1)^tbD (op less)+(2*D+2) := by
    have h₁ := ht.trans tc
    have h₂ := (ho 0).trans lc
    change XProg.totalTimeB (.prog (code less W)) 3 0 (2*W) ≤ _
    unfold XProg.totalTimeB
    dsimp only [A] at *; omega
  have st : (code less W).size+(2*W+3)+2≤S := by
    have h := DHM.size_le_of_loopFree lf
    rw [pc] at h
    change pre.size+(op less).size+(2*W+3)+2≤S
    dsimp [S];omega
  have dd : (machine less W).descLen ≤ 6*S*3^11*(48+S) := by
    rw [machine,XProg.descLen_toMachineB,XProg.card_state,XProg.size_prog]
    simp only [pow_zero,mul_one]
    have sz : Nat.size ((code less W).size+(2*W+3)+2) ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans st
    gcongr
    unfold Machine.entryBits;simp only [Nat.size_zero];omega
  exact Nat.add_le_add tm dd

end Foundations.RSAHashDifference
