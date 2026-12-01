import Definitions.Def_Foundations_NoncePadJournalGate

/-! Commit a GCM encryption reply and its replay keys only on the first use of its nonce,
or suppress the result of a terminal verification if its record has been seen. -/
namespace Foundations.GaloisJournalSelect
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open NoncePadJournalGate (W input)
def select (D : ℕ) : Prog 42 := .ifBit 1 (frmL 41 D [5,4]) (frmL 41 D [2,3])
noncomputable def post (D : ℕ) := parseM [1,2,3,4] (select D) (D+2) (8*D+8)
theorem selected (D : ℕ) (hit : Bool) (ans next log : W) (ha : ans.length≤D) (hn : next.length≤D) (hl : log.length≤D) :
    (post D).run (encodeTuple [[hit],ans,next,log])=PMF.pure (if hit then encodeTuple [[],log] else encodeTuple [ans,next]) := by
  have cf : (select D).CoinFree := Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩
  rw [post,run_parseM _ (by unfold Reserved;decide) _ (show (select D).LoopFree from ⟨lf_frmL ..,lf_frmL ..⟩) cf _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  cases hit <;> simp only [select,run_ifBit,ld,updApp,hd,Bool.false_eq_true,ite_false,ite_true] <;>
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by simp [ld,updApp,ha,hl,hn])] <;> simp [ld,updApp]
  rw [run_frmL_full 41 D [2,3] _ (by decide) (by decide) (by simp [ha,hn])]
  simp
noncomputable def machine (C H : ℕ) := Carry.carry (NoncePadJournalGate.pre C) (NoncePadTerminal.scan C H) (post (2*C)) (18*C+12)
theorem check (C H : ℕ) (needle ans delta : W) (xs : List W) (hw : needle.length≤C) (ha : ans.length≤C)
    (hd : delta.length≤C) (hl : (encodeTuple xs).length≤C) (count : xs.length≤H) (each : ∀ w∈xs,w.length≤C) :
    (machine C H).run (encodeTuple [input needle ans delta,encodeTuple xs])=
      PMF.pure (if needle∈xs then encodeTuple [[],encodeTuple xs] else encodeTuple [ans,delta++encodeTuple xs]) := by
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _ (NoncePadJournalGate.prepare C needle ans delta _ hw ha hd hl)
    (by generalize encodeTuple xs=log at *;simp [GGM.length_encodeTuple'];omega),
    (NoncePadTerminal.scan_law C H needle xs hw hl count each).2,PMF.pure_bind,selected (2*C) _ _ _ _ (by omega) (by simp;omega) (by omega)]
  simp
end Foundations.GaloisJournalSelect
