import Definitions.Def_Foundations_SealedTagOnlineSigning

/-! Route a raw encryption request using the count in the machine's private transcript. -/
namespace Foundations.SealedTagTrialRequest
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM EtMR HashSignS
open SealedTagOneSignature (History W)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open SealedTagSigningGate (dummy dummyLen forms)
def save (B : ℕ) : Prog 42 := frmL 12 B [2,6,7,9] ⨾ frmL 41 (8*B+4) [11,12]
noncomputable def decideP (p : MAC.Params) (j : ℕ) : Prog 42 :=
  .prim (.copy 7 41) ⨾ .prim (.clear 41) ⨾ putW 5 (List.replicate j true) ⨾ .prim (.eq 3 5 6) ⨾
  .ifBit 7 (.ifBit 6 (.prim (.copy 11 2)) (putW 11 (dummy p))) (putW 11 (dummy p))
noncomputable def core (p : MAC.Params) (B j : ℕ) : Prog 42 :=
  .prim (.copy 9 1) ⨾ rdN 3 1 38 (B+1) ⨾ .prim (.copy 39 2) ⨾ OneAssociatedHostGate.scan (forms p) ⨾
    decideP p j ⨾ save B
noncomputable def machine (p : MAC.Params) (B j : ℕ) := parseM [1,2] (core p B j) (B+1) (4*B+2)
theorem shape (p : MAC.Params) (B j : ℕ) : (core p B j).LoopFree ∧ (core p B j).CoinFree := by
  have scan := OneAssociatedHostGate.shape (forms p)
  refine ⟨⟨trivial,lf_rdN ..,trivial,scan.1,⟨trivial,trivial,loopFree_putW ..,trivial,⟨trivial,loopFree_putW ..⟩,loopFree_putW ..⟩,
    lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [core,decideP,save,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,cf_rdN ..,trivial,scan.2,⟨trivial,trivial,coinFree_putW ..,trivial,⟨trivial,coinFree_putW ..⟩,coinFree_putW ..⟩,cf_frmL ..,cf_frmL ..⟩
def request (p : MAC.Params) (j : ℕ) (m : W) (s : History) :=
  if MAC.IsMsg p m ∧ s.length=j then m else dummy p
def saved (p : MAC.Params) (j : ℕ) (m : W) (s : History) :=
  encodeTuple [m,[decide (s.length=j)],EtMM.flagW (decide (MAC.IsMsg p m)),state s]
theorem pack (B : ℕ) (s : Store 42) (req m count admit st : W) (h₁ : s 2=m) (h₂ : s 6=count)
    (h₃ : s 7=admit) (h₄ : s 9=st) (h₅ : s 11=req) (a : s 12=[]) (b : s 41=[])
    (hm : m.length≤B) (hc : count.length≤B) (ha : admit.length≤B) (hs : st.length≤B) (hr : req.length≤B) :
    (save B).run s 41=encodeTuple [req,encodeTuple [m,count,admit,st]] := by
  rw [save,run_seq,run_frmL_full 12 B [2,6,7,9] s (by decide) (by decide) (by simp [h₁,h₂,h₃,h₄,hm,hc,ha,hs]),
    run_frmL_full 41 (8*B+4) [11,12] _ (by decide) (by decide) (by simp [clrL,h₁,h₂,h₃,h₄,h₅,a,GGM.length_encodeTuple'];omega)]
  simp [clrL,h₁,h₂,h₃,h₄,h₅,a,b]
theorem law (p : MAC.Params) (B j : ℕ) (m : W) (rs : History) (hm : m.length≤B)
    (hs : (state rs).length≤B) (hdummy : dummyLen p≤B) :
    (machine p B j).run (encodeTuple [state rs,m])=PMF.pure (encodeTuple [request p j m rs,saved p j m rs]) := by
  have count : (tally rs).length≤B := by simp [state,GGM.length_encodeTuple'] at hs;omega
  have pos : 1≤B := by have := Nat.zero_le (p.msgLens.sup id);dsimp [dummyLen] at hdummy;omega
  have req : (request p j m rs).length≤B := by unfold request;split <;> simp_all [dummy]
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by rw [PRFMAC.length_two];omega)]
  apply congrArg PMF.pure
  let a := ld ([1,2]:List (Fin 42)) [state rs,m]
  change (core p B j).run a 41=_
  rw [core,run_seq,run_prim,run_seq,run_rdN (by decide : (3:Fin 42)≠1) (by decide) (by decide)
    (tally rs) (encodeTuple [packed rs,publicLog rs]) _ _ (by simp [a,ld,updApp,Prim.apply,state,encodeTuple_cons])
    (by rfl) (by omega),run_seq,run_prim,run_seq,run_seq]
  let b := (Prim.copy (9:Fin 42) 1).apply a
  let c := (Prim.copy (39:Fin 42) 2).apply (Function.update (Function.update b 3 (b 3++tally rs)) 1 (encodeTuple [packed rs,publicLog rs]))
  let z := (OneAssociatedHostGate.scan (forms p)).run c
  change (save B).run ((decideP p j).run z) 41=_
  have scan := OneAssociatedHostGate.law (forms p) c
  have f : z 41=EtMM.flagW (decide (MAC.IsMsg p m)) := by
    simpa [z,c,b,a,ld,updApp,Prim.apply,SealedTagSigningGate.admits] using scan.1
  have same (i : Fin 42) (h : i≠30) (h' : i≠41) : z i=c i := scan.2 i h h'
  have z2 : z 2=m := (same 2 (by decide) (by decide)).trans rfl
  have z3 : z 3=tally rs := (same 3 (by decide) (by decide)).trans rfl
  have z9 : z 9=state rs := (same 9 (by decide) (by decide)).trans rfl
  have z12 : z 12=[] := (same 12 (by decide) (by decide)).trans rfl
  have eq : (tally rs==List.replicate j true)=decide (rs.length=j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun e => by simpa [tally] using congrArg List.length e,fun e => by simp [tally,e]⟩
  have compare : tally rs=List.replicate j true ↔ rs.length=j := by
    exact ⟨fun e => by simpa [tally] using congrArg List.length e,fun e => by simp [tally,e]⟩
  let y := (decideP p j).run z
  change (save B).run y 41=_
  apply pack B y (request p j m rs) m [decide (rs.length=j)] (EtMM.flagW (decide (MAC.IsMsg p m))) (state rs)
  all_goals try assumption
  all_goals by_cases ha : MAC.IsMsg p m <;> by_cases he : rs.length=j <;>
    simp [y,decideP,run_seq,run_prim,run_putW,Prim.apply,run_ifBit,EtMM.flagW,hd,request,z2,z3,z9,z12,f,compare,eq,ha,he,pos]
end Foundations.SealedTagTrialRequest
