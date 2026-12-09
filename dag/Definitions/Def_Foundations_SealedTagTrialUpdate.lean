import Definitions.Def_Foundations_SealedTagAppendTape
import Definitions.Def_Foundations_SealedTagRecordSampler

/-! Sample a complete pad, retain it only at the selected row, and update both histories. -/
namespace Foundations.SealedTagTrialUpdate
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open SealedTagOneSignature (Row History record wire W)
open SealedTagRecordTape (privateWord)
open SealedTagAppendTape (tally publicLog state)
open SealedTagHistorySearch (packed)
def chooseRow : Prog 42 := .ifBit 2 (nop 11) (.prim (.copy 11 10))
def serialize (B : ℕ) : Prog 42 := rdL 1 39 (B+1) [10,11] ⨾ chooseRow ⨾ frmL 41 B [10,11,3,4,5]
noncomputable def normalize (B : ℕ) := parseM [1,2,3,4,5] (serialize B) (4*B+4) (20*B+24)
theorem shape (B : ℕ) : (serialize B).LoopFree ∧ (serialize B).CoinFree :=
  ⟨⟨lf_rdL ..,⟨trivial,trivial⟩,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩⟩
theorem normalized (B : ℕ) (pub priv a b c : W) (keep : Bool) (hw : pub.length≤B) (hp : priv.length≤B)
    (ha : a.length≤B) (hb : b.length≤B) (hc : c.length≤B) :
    (normalize B).run (encodeTuple [encodeTuple [pub,priv],[keep],a,b,c])=
      PMF.pure (encodeTuple [pub,if keep then priv else pub,a,b,c]) := by
  let s := ld ([1,2,3,4,5]:List (Fin 42)) [encodeTuple [pub,priv],[keep],a,b,c]
  rw [normalize,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp [GGM.length_encodeTuple'];omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  change (serialize B).run s 41=_
  rw [serialize,run_seq,run_rdL (by decide : (1:Fin 42)≠39) _ [10,11] [pub,priv] [] _ rfl
    (by decide) (by decide) (by simp;omega) (by simp [s,ld,updApp]) (by rfl),run_seq]
  let y := Function.update (updApp s [10,11] [pub,priv]) 1 []
  have e : chooseRow.run y = if keep then y else (Prim.copy (11:Fin 42) 10).apply y := by
    cases keep <;> simp [chooseRow,run_ifBit,run_nop,run_prim,y,s,ld,updApp,hd]
  change (frmL 41 B [10,11,3,4,5]).run (chooseRow.run y) 41=_
  rw [e]
  cases keep <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      simp [y,s,ld,updApp,Prim.apply,hw,hp,ha,hb,hc])] <;> simp [y,s,ld,updApp,Prim.apply,clrL]

noncomputable def commit (B : ℕ) := (normalize B).andThenLin (SealedTagAppendTape.machine B)
noncomputable def machine (B v n : ℕ) := (Carry.onFirst (SealedTagRecordSampler.machine B v n true) (32*(B+1))).andThenLin (commit B)
theorem update (B v n : ℕ) (keep : Bool) (m tag : W) (rs : History) (hm : m.length+tag.length≤B)
    (hv : v≤B) (hn : n≤B) (ht : rs.length≤B) (hp : (packed rs).length≤B) (hw : (publicLog rs).length≤B)
    (room : 4*v+4*(m.length+tag.length)+2*n+5≤B) :
    (machine B v n).run (encodeTuple [encodeTuple [m,tag],[keep],tally rs,packed rs,publicLog rs])=
      (uniformWord v).bind fun iv => (uniformWord n).map fun pad =>
        let r := record keep m tag iv pad
        encodeTuple [wire r,state (r::rs)] := by
  have tallyFit : (tally rs).length≤B := by simpa [tally] using ht
  let rest := encodeTuple [[keep],tally rs,packed rs,publicLog rs]
  have fit : (MultiTapeTM.frame (encodeTuple [m,tag])++rest).length≤32*(B+1) := by
    simp [rest,GGM.length_encodeTuple',length_frame];omega
  rw [machine,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ fit,
    SealedTagRecordSampler.law B v n true m tag hv hn hm,PMF.bind_map,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro iv hi
  have hi := BitString.length_of_mem_support_uniformList hi
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro pad h
  have h := BitString.length_of_mem_support_uniformList h
  let r := record true m tag iv pad
  have len : (wire r).length≤B ∧ (privateWord r).length≤B := by
    simp [r,wire,record,privateWord,GGM.length_encodeTuple',OTP.length_xorWord,hi,h];omega
  change (commit B).run (encodeTuple [encodeTuple [wire r,privateWord r],[keep],tally rs,packed rs,publicLog rs])=_
  rw [commit,Machine.run_andThenLin,normalized B _ _ _ _ _ keep len.1 len.2 tallyFit hp hw,PMF.pure_bind]
  cases keep
  · exact SealedTagAppendTape.law B (record false m tag iv pad) rs len.1 len.1 ht hp hw
  · exact SealedTagAppendTape.law B r rs len.1 len.2 ht hp hw
theorem normalCost (B : ℕ) : (normalize B).cost≤KM*(512*(B+1))^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [serialize,chooseRow,pcount,pcount_rdL,pcount_frmL,Prog.nop];omega
noncomputable def budget (B v n : ℕ) :=
  500000*(Carry.onFirstFactor (32*(B+1))*SealedTagRecordSampler.budget B v n)*
    (500000*(KM*(512*(B+1))^2)*(KM*1024^2*(B+1)^2))
theorem cost (B v n : ℕ) : (machine B v n).cost≤budget B v n := by
  obtain ⟨_,rfl,app⟩ := SealedTagAppendTape.cost
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (SealedTagRecordSampler.cost B v n true))
  · exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (normalCost B)) (app B))
end Foundations.SealedTagTrialUpdate
