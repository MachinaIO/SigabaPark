import Definitions.Def_Foundations_SealedTagTrialRequest

/-! Stop after the public transaction quota, preserving the private transcript and real signer log. -/
namespace Foundations.SealedTagTrialCap
open SigabaNeo Tape Tape.Prog GlueP GGMHM ElGamalM EtMR
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
def message (p : MAC.Params) (H : ℕ) (m : W) (rs : History) :=
  if rs.length=H then SealedTagSigningGate.dummy p else m
def program (p : MAC.Params) (B H : ℕ) : Prog 42 := .prim (.copy 3 1) ⨾ rdN 4 3 39 (B+1) ⨾
  putW 5 (List.replicate H true) ⨾ .prim (.eq 4 5 6) ⨾
  .ifBit 6 (putW 2 (SealedTagSigningGate.dummy p)) (nop 2) ⨾ frmL 41 B [1,2]
noncomputable def machine (p : MAC.Params) (B H : ℕ) := parseM [1,2] (program p B H) (B+1) (4*B+2)
theorem shape (p : MAC.Params) (B H : ℕ) : (program p B H).LoopFree ∧ (program p B H).CoinFree := by
  refine ⟨⟨trivial,lf_rdN ..,loopFree_putW ..,trivial,⟨loopFree_putW ..,trivial⟩,lf_frmL ..⟩,?_⟩
  simp only [program,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,cf_rdN ..,coinFree_putW ..,trivial,⟨coinFree_putW ..,rfl⟩,cf_frmL ..⟩
theorem capped (p : MAC.Params) (B H : ℕ) (m : W) (rs : History) (hm : m.length≤B) (hs : (state rs).length≤B)
    (hd : SealedTagSigningGate.dummyLen p≤B) :
    (machine p B H).run (encodeTuple [state rs,m])=PMF.pure (encodeTuple [state rs,message p H m rs]) := by
  have ht : (tally rs).length≤B := by simp [state,GGM.length_encodeTuple'] at hs;omega
  have eq : tally rs=List.replicate H true ↔ rs.length=H :=
    ⟨fun e => by simpa [tally] using congrArg List.length e,fun e => by simp [tally,e]⟩
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by rw [PRFMAC.length_two];omega)]
  let s := ld ([1,2]:List (Fin 42)) [state rs,m]
  apply congrArg PMF.pure
  change (program p B H).run s 41=_
  rw [program,run_seq,run_prim,run_seq,run_rdN (by decide : (4:Fin 42)≠3) (by decide) (by decide)
    (tally rs) (encodeTuple [packed rs,publicLog rs]) _ _ (by simp [s,ld,updApp,state,Prim.apply,encodeTuple_cons])
    rfl (by omega),run_seq,run_putW,run_seq,run_prim,run_seq,run_ifBit]
  by_cases h : rs.length=H <;>
    simp only [s,ld,updApp,Prim.apply,Function.update_self,Function.update_of_ne,Fin.reduceFinMk,
      List.nil_append,hd,beq_iff_eq,eq,h,ite_true,ite_false,run_nop,run_putW,message] <;>
    rw [run_frmL_full 41 B [1,2] _ (by decide) (by decide) (by
      simp [s,ld,updApp,Prim.apply,run_putW,run_nop,hd,eq,h,SealedTagSigningGate.dummy,hs,hm])] <;>
    simp [s,ld,updApp,Prim.apply,clrL,run_putW,run_nop,hd,eq,h]
end Foundations.SealedTagTrialCap
