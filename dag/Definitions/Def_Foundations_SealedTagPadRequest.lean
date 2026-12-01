import Definitions.Def_Foundations_SealedTagTrialExchange
import Definitions.Def_Foundations_RandomNonceWire

/-! After admission, sample the runtime IV and retain it with the original signing context. -/
namespace Foundations.SealedTagPadRequest
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state)
def body (C : ℕ) : Prog 42 := .prim (.copy 3 38) ⨾ frmL 4 C [3,2] ⨾ frmL 41 (4*C+2) [38,4]
noncomputable def sampler (C v : ℕ) := parseCM [1,2] v (body C) (C+1) (4*C+2)
theorem sample (C v : ℕ) (q saved : W) (hq : q.length≤C) (hs : saved.length≤C) (hv : v≤C) :
    (sampler C v).run (encodeTuple [q,saved])=(uniformWord v).map (fun iv => encodeTuple [iv,encodeTuple [iv,saved]]) := by
  have h : (body C).LoopFree ∧ (body C).CoinFree := ⟨⟨trivial,lf_frmL ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩
  rw [sampler,run_parseCM _ (by unfold Reserved;decide) _ _ h.1 h.2 _ _ _ rfl (by simp;omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have lim : z.length=v := BitString.length_of_mem_support_uniformList hz
  rw [body,run_seq,run_prim,run_seq,run_frmL_full 4 C [3,2] _ (by decide) (by decide)
    (by simp [Prim.apply,ld,updApp,Function.update_apply];omega),
    run_frmL_full 41 (4*C+2) [38,4] _ (by decide) (by decide) (by simp [Prim.apply,ld,updApp,clrL,GGM.length_encodeTuple',Function.update_apply];omega)]
  simp [Prim.apply,ld,updApp,clrL,Function.update_apply]
noncomputable def machine (p : MAC.Params) (B H v : ℕ) :=
  (SealedTagTrialExchange.prepare p B H 0).andThenLin (sampler (16*(B+1)) v)
theorem request (p : MAC.Params) (B H v : ℕ) (m : W) (rs : History) (hm : m.length≤B)
    (hs : (state rs).length≤B) (hd : SealedTagSigningGate.dummyLen p≤B) (hv : v≤B) :
    let msg := SealedTagTrialCap.message p H m rs
    (machine p B H v).run (encodeTuple [state rs,m])=
      (uniformWord v).map (fun iv => encodeTuple [iv,encodeTuple [iv,SealedTagTrialRequest.saved p 0 msg rs]]) := by
  intro msg
  have len : msg.length≤B := by
    dsimp only [msg,SealedTagTrialCap.message];split <;> simp_all [SealedTagSigningGate.dummy]
  have hq : (SealedTagTrialRequest.request p 0 msg rs).length≤B := by
    unfold SealedTagTrialRequest.request;split <;> simp_all [SealedTagSigningGate.dummy]
  have hf : (EtMM.flagW (decide (MAC.IsMsg p msg))).length≤1 := by cases decide (MAC.IsMsg p msg) <;> decide
  rw [machine,Machine.run_andThenLin,SealedTagTrialExchange.prepare,Machine.run_andThenLin,
    SealedTagTrialCap.capped p B H m rs hm hs hd,PMF.pure_bind,SealedTagTrialRequest.law p B 0 msg rs len hs hd,PMF.pure_bind]
  exact sample _ _ _ _ (by omega) (by simp [SealedTagTrialRequest.saved,GGM.length_encodeTuple'];omega) (by omega)
end Foundations.SealedTagPadRequest
