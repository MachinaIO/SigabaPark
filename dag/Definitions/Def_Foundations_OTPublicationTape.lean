import Definitions.Def_Foundations_PRFOutputBlocksGenerator

/-! Boneh–Shoup §11.6.4, pp. 456–457. Given a flat table of fixed-width
item keys, prepare independent AE calls and a suffix of disclosed item keys.
The program embeds only the public database and its ordered item indices. -/
namespace Foundations.OTPublication
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open RevocationTree.SenderPrep (arg emit emit_law emit_lf emit_cf load load_law slice)
abbrev W := List Bool
abbrev Op := ℕ × Option W
def request (pw flat : W) (w : ℕ) (a : Op) : W :=
  match a.2 with
  | some m => arg pw (slice flat w a.1) m
  | none => slice flat w a.1

def one (pw : W) (w N : ℕ) (a : Op) : Prog 42 :=
  load w a.1 ⨾ match a.2 with
  | some m => putW 5 m ⨾ emit pw N
  | none => frmN 41 4 w

def program (pw : W) (w N : ℕ) : List Op → Prog 42
  | [] => nop 41
  | a::xs => one pw w N a ⨾ program pw w N xs

theorem one_flags (pw : W) (w N : ℕ) (a : Op) : (one pw w N a).LoopFree ∧ (one pw w N a).CoinFree := by
  obtain ⟨i,_|m⟩ := a <;>
    simp [one,load,Prog.LoopFree,CoinFree,coinFreeB,lf_dropL,lf_mvL,loopFree_putW,emit_lf,lf_frmN,
      show (dropL (6:Fin 42) (i*w)).coinFreeB=true from cf_dropL ..,
      show (mvL (4:Fin 42) 6 w).coinFreeB=true from cf_mvL ..,
      show (frmN (41:Fin 42) 4 w).coinFreeB=true from cf_frmN ..,
      show (emit pw N).coinFreeB=true from emit_cf ..] <;> exact coinFree_putW ..

theorem flags (pw : W) (w N : ℕ) (xs : List Op) :
    (program pw w N xs).LoopFree ∧ (program pw w N xs).CoinFree := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons a xs ih => exact ⟨⟨(one_flags ..).1,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq (one_flags ..).2 ih.2⟩

theorem one_law (pw : W) (w N : ℕ) (a : Op) (s : Store 42) (hs : s 7=[])
    (hw : (request pw (s 10) w a).length≤N) :
    let t := run (one pw w N a) s
    t 7=[] ∧ t 10=s 10 ∧ t 41=s 41++MultiTapeTM.frame (request pw (s 10) w a) := by
  obtain ⟨i,_|m⟩ := a <;> obtain ⟨l4,l5,l7,l10,l38,l41⟩ := load_law w i s
  · simp only [one,request,run_seq]
    rw [run_frmN (by decide) w _ (by rw [l4]; exact List.length_take_le ..)]
    simp [l7,hs,l10,l41,l4]
  · simp only [one,request,run_seq,run_putW]
    let v := Function.update (run (load w i) s) (5:Fin 42) m
    obtain ⟨h7,h10,_,h41⟩ := emit_law pw N v (by simpa [v,l7] using hs)
      (by simpa [v,l4,request] using hw)
    exact ⟨h7,by simpa [v,l10] using h10,by simpa [v,l41,l4] using h41⟩

theorem program_law (pw : W) (w N : ℕ) (xs : List Op) (s : Store 42) (hs : s 7=[])
    (hw : ∀ a ∈ xs, (request pw (s 10) w a).length≤N) :
    run (program pw w N xs) s 41 = s 41 ++ encodeTuple (xs.map (request pw (s 10) w)) := by
  induction xs generalizing s with
  | nil => simp [program,run_nop,encodeTuple_nil]
  | cons a xs ih =>
    obtain ⟨h7,h10,h41⟩ := one_law pw w N a s hs (hw _ (.head ..))
    rw [program,run_seq,ih _ h7 (by rw [h10];exact fun a ha => hw a (.tail _ ha)),h10,h41]
    simp [encodeTuple_cons,List.append_assoc]

noncomputable def prepare (pw : W) (w N : ℕ) (xs : List Op) := parseM [9,10] (program pw w N xs) N N

theorem prepare_run (pw pp flat : W) (w N : ℕ) (xs : List Op) (hin : (encodeTuple [pp,flat]).length≤N)
    (hw : ∀ a ∈ xs, (request pw flat w a).length≤N) :
    (prepare pw w N xs).run (encodeTuple [pp,flat]) = PMF.pure (encodeTuple (xs.map (request pw flat w))) := by
  have hh := hin
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,Prog.length_frame,List.length_nil] at hh
  rw [prepare,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl (by simp;omega) hin,
    program_law _ _ _ _ _ (by simp [ld,updApp]) (by simpa [ld,updApp] using hw)]
  simp [ld,updApp]

def unitBound (pw : W) (w N i L : ℕ) := 100*(N+w+pw.length+L+1)+i*w
theorem count (pw : W) (w N i L : ℕ) (xs : List Op)
    (h : ∀ a ∈ xs, a.1 ≤ i ∧ (a.2.getD []).length≤L) :
    pcount (program pw w N xs) ≤ xs.length*(unitBound pw w N i L)+1 := by
  induction xs with
  | nil => simp [program,nop,pcount]
  | cons a xs ih =>
    obtain ⟨ha,hm⟩ := h a (.head ..)
    have ht := ih (fun b hb => h b (.tail _ hb))
    have hv := Nat.mul_le_mul_right w ha
    obtain ⟨j,_|m⟩ := a <;> simp_all only [Option.getD_some,Option.getD_none,
      program,one,load,emit,pcount,pcount_dropL,pcount_mvL,pcount_putW,pcount_frmL,pcount_frmN,
      List.length_cons,List.length_nil,Nat.succ_mul,unitBound] <;> omega

theorem prepare_cost (pw : W) (w N i L : ℕ) (xs : List Op)
    (h : ∀ a ∈ xs, a.1 ≤ i ∧ (a.2.getD []).length≤L) :
    (prepare pw w N xs).cost ≤ KM*(20*N+xs.length*unitBound pw w N i L+12)^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := count pw w N i L xs h
  simp only [List.length_cons,List.length_nil]
  omega

end Foundations.OTPublication
