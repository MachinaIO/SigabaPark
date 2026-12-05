import Definitions.Def_Foundations_OneAssociatedSealTape
import Definitions.Def_Foundations_OneAssociatedPrivacyRequest

/-! Run the component MAC after the external cipher answers and save
the unique replay row. A dummy transaction returns the prior replay state. -/
set_option maxRecDepth 4096
namespace Foundations.OneAssociatedPrivacyReply
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM CSM TDFExchange
open OneAssociatedGame (W)
open LinearSigma.Generic (stage stage_run charge cost_stage)
def args (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 7 3 (by decide)).seq <|
  (Move.write 7 5 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 6 (by decide))
theorem prepare (B : ℕ) (c flag d st : W) (hc : c.length≤B) (hf : flag.length≤B) (hd : d.length≤B) (hs : st.length≤B) :
    (router (args B).block).run (encodeTuple [c,flag,d,st])=PMF.pure (encodeTuple [encodeTuple [c,d],flag,st]) := by
  rw [run_move]
  · simp [args,Move.seq,Move.write,Move.read,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [args,Move.seq,Move.write,Move.read,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
def openRow (N : ℕ) := rdL (3:Fin 42) 9 (N+1) [6,7] ⨾ frmL 8 N [7] ⨾ frmL 41 (2*N+1) [6,8]
def finish (N : ℕ) : Prog 42 := .ifBit 4 (openRow N) (frmL 41 N [6,5])
def scale (B : ℕ) := 64*(B+1)
noncomputable def last (B : ℕ) := parseM [3,4,5] (finish (scale B)) (scale B+1) (8*scale B+4)
theorem shape (N : ℕ) : (finish N).LoopFree ∧ (finish N).CoinFree := by
  exact ⟨⟨⟨lf_rdL ..,lf_frmL ..,lf_frmL ..⟩,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩,cf_frmL ..⟩⟩
def output (flag c t d st : W) : W × W :=
  let w := encodeTuple [c,t]
  if hd flag then (w,encodeTuple [encodeTuple [w,d]]) else ([],st)
theorem last_law (B : ℕ) (c t d flag st : W) (hc : c.length≤B) (ht : t.length≤B) (hf : flag.length≤B) (hd' : d.length≤B) (hs : st.length≤B) :
    let r := output flag c t d st
    (last B).run (encodeTuple [OneAssociatedSealTape.reply c t d,flag,st])=PMF.pure (encodeTuple [r.1,r.2]) := by
  intro r
  let w := encodeTuple [c,t]
  let row := encodeTuple [w,d]
  let s := ld ([3,4,5]:List (Fin 42)) [encodeTuple [w,row],flag,st]
  have l₁ : w.length≤ scale B := by simp [w,GGM.length_encodeTuple',scale];omega
  have l₂ : row.length≤ scale B := by simp [w,row,GGM.length_encodeTuple',scale];omega
  have l₃ : (encodeTuple [w,row]).length≤ scale B := by simp [w,row,GGM.length_encodeTuple',scale];omega
  change (last B).run (encodeTuple [encodeTuple [w,row],flag,st])=_
  rw [last,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> unfold scale at * <;> omega)
    (by rw [GGM.length_encodeTuple' [encodeTuple [w,row],flag,st]];simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];unfold scale at *;omega)]
  apply congrArg PMF.pure
  change (finish (scale B)).run s 41=_
  rw [finish,run_ifBit,show s 4=flag from rfl]
  by_cases yes : hd flag=true
  · rw [if_pos yes,openRow,run_seq,run_rdL (by decide) (scale B+1) [6,7] [w,row] [] s rfl (by decide) (by decide) (by simp;omega) (by simp [s,ld,updApp]) rfl,
      run_seq,run_frmL_full 8 (scale B) [7] _ (by decide) (by decide) (by simp [s,ld,updApp,l₂]),
      run_frmL_full 41 (2*scale B+1) [6,8] _ (by decide) (by decide) (by simp [s,ld,updApp,clrL,GGM.length_encodeTuple' [row]];omega)]
    simp [r,output,yes,s,ld,updApp,clrL,w,row]
  · rw [if_neg yes,run_frmL_full 41 (scale B) [6,5] s (by decide) (by decide) (by simp [s,ld,updApp,scale];omega)]
    simp [r,output,yes,s,ld,updApp,clrL]
noncomputable def machine (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :=
  stage B (args B) (OneAssociatedSealTape.signer B p I k) (last B)
noncomputable def outcome (p : MAC.Params) (I : Impl MAC.sig) (k flag c d st : W) :=
  (MAC.sign p I k (encodeTuple [c,d])).map fun t => output flag c t d st
theorem law (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k c flag d st : W) (hk : k.length≤B)
    (hp : (MAC.paramsWord p).length≤B) (ht : (I.machine MAC.Alg.sign).time≤B)
    (hc : c.length≤B) (hf : flag.length≤B) (hd : d.length≤B) (hs : st.length≤B) :
    (machine B p I k).run (encodeTuple [c,flag,d,st])=(outcome p I k flag c d st).map (fun r => encodeTuple [r.1,r.2]) := by
  let D := MAC.sign p I k (encodeTuple [c,d])
  let f := fun z => (last B).run (encodeTuple [z,flag,st])
  rw [machine,stage_run B _ _ _ _ (encodeTuple [c,d]) [flag,st] (D.map fun t => OneAssociatedSealTape.reply c t d) f
    (prepare B c flag d st hc hf hd hs) (OneAssociatedSealTape.sign_law B p I k c d hp hk hc hd ht)
    (by simp [cap,GGM.length_encodeTuple'];omega) (fun _ _ => rfl),PMF.bind_map]
  unfold outcome
  rw [PMF.map_comp,←PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro t h
  exact last_law B c t d flag st hc ((ElGamalR.length_out1_le I MAC.Alg.sign _ _ t h).trans ht) hf hd hs
def budget (B signCost : ℕ) := charge B (OneAssociatedSealTape.signBudget B signCost)*(KM*(1024*(scale B+1))^2)
theorem cost (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :
    (machine B p I k).cost≤budget B (I.machine MAC.Alg.sign).cost := by
  apply (cost_stage B _ _ _ _ (by exact of_decide_eq_true rfl) (OneAssociatedSealTape.sign_cost ..)).trans
  apply Nat.mul_le_mul_left
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [finish,openRow,pcount,pcount_rdL,pcount_frmL];omega
end Foundations.OneAssociatedPrivacyReply
