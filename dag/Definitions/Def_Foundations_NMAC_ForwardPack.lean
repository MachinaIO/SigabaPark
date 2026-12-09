import Definitions.Def_Foundations_NMAC_ForwardKey
import Definitions.Def_Foundations_NMAC_ComparePhase

/-! # Packing the host request after the keyed cascade

An invalid input produces a request for the empty word. For positive PRF
input length the host rejects it. Both branches retain the framed key. -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM

def packRegs : List (Fin 42) := [1,2,9]

def finishReq (pad : List Bool) (T B : ℕ) : Prog 42 :=
  rdN 4 1 5 (B+1) ⨾
  .ifBlank 9 (NumberKit.emitW 4 pad) (.prim (.clear 4)) ⨾
  frmN 6 4 (B+pad.length) ⨾ NumberKit.emitW 6 (unary T) ⨾
  frmN 7 2 B ⨾ frmL 41 (2*(B+pad.length)+T+2) [6,7]

noncomputable def packMachine (pad : List Bool) (T B : ℕ) :=
  parseM packRegs (finishReq pad T B) (B+1) B

theorem finishReq_lf (pad : List Bool) (T B : ℕ) : (finishReq pad T B).LoopFree :=
  ⟨lf_rdN ..,⟨DHM.lf_emitW ..,trivial⟩,lf_frmN ..,DHM.lf_emitW ..,lf_frmN ..,lf_frmL ..⟩

theorem finishReq_cf (pad : List Bool) (T B : ℕ) : (finishReq pad T B).CoinFree := by
  apply EtMR.cf_seq2 (cf_rdN ..)
  apply EtMR.cf_seq2
  · simpa [CoinFree,coinFreeB] using NumberKit.coinFree_emitW (4 : Fin 42) pad
  exact EtMR.cf_seq2 (cf_frmN ..) (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..)
    (EtMR.cf_seq2 (cf_frmN ..) (cf_frmL ..)))

private theorem packTail (B T : ℕ) (pad a x : List Bool) (s : Store 42)
    (h4 : s 4 = x) (h6 : s 6 = []) (h7 : s 7 = []) (h2 : s 2 = a) (h41 : s 41 = [])
    (hx : x.length ≤ B+pad.length) (ha : a.length ≤ B) :
    run (frmN 6 4 (B+pad.length) ⨾ NumberKit.emitW 6 (unary T) ⨾
        frmN 7 2 B ⨾ frmL 41 (2*(B+pad.length)+T+2) [6,7]) s 41 =
      encodeTuple [ComparePhase.request x T,encodeKey (some a)] := by
  let v := Function.update (Function.update s 6 (MultiTapeTM.frame x)) 4 []
  have hv : run (frmN 6 4 (B+pad.length)) s = v := by
    rw [run_frmN (by decide) _ _ (by simpa [h4] using hx),h4,h6,List.nil_append]
  let w := Function.update v 6 (ComparePhase.request x T)
  have hw : run (NumberKit.emitW 6 (unary T)) v = w := by
    rw [NumberKit.run_emitW]; rfl
  let z := Function.update (Function.update w 7 (MultiTapeTM.frame a)) 2 []
  have hw2 : w 2 = a := h2
  have hw7 : w 7 = [] := h7
  have hz : run (frmN 7 2 B) w = z := by
    rw [run_frmN (by decide) _ _ (by simpa [hw2] using ha),hw7,hw2,List.nil_append]
  have hz6 : z 6 = ComparePhase.request x T := rfl
  have hz7 : z 7 = MultiTapeTM.frame a := rfl
  have hz41 : z 41 = [] := h41
  rw [run_seq,hv,run_seq,hw,run_seq,hz,run_frmL 41 _ [6,7] _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl) <;> simp [hz6,hz7,ComparePhase.request,length_frame] <;> omega)]
  simp [hz41,hz6,hz7,encodeKey]

theorem pack_law (pad t a flag : List Bool) (T B : ℕ) (ht : t.length ≤ B) (ha : a.length ≤ B) :
    run (finishReq pad T B) (ld packRegs [MultiTapeTM.frame t,a,flag]) 41 =
      encodeTuple [ComparePhase.request (if flag = [] then t++pad else []) T,encodeKey (some a)] := by
  let s := ld packRegs [MultiTapeTM.frame t,a,flag]
  let u := Function.update (Function.update s 4 t) 1 []
  have hr : run (rdN 4 1 5 (B+1)) s = u := by
    rw [run_rdN (by decide) (by decide) (by decide) t [] _ _ (by simp; rfl) rfl (by omega)]
    rfl
  have hu9 : u 9 = flag := rfl
  change run (finishReq pad T B) s 41 = _
  rw [finishReq,run_seq,hr,run_seq,run_ifBlank,hu9]
  split <;> rename_i h
  · rw [NumberKit.run_emitW]
    exact packTail _ _ _ _ _ _ rfl rfl rfl rfl rfl (by simp; omega) ha
  · rw [run_prim]
    exact packTail _ _ _ _ _ _ rfl rfl rfl rfl rfl (by simp) ha

theorem run_packMachine (pad t a flag : List Bool) (T B : ℕ)
    (h : (encodeTuple [MultiTapeTM.frame t,a,flag]).length ≤ B) :
    (packMachine pad T B).run (encodeTuple [MultiTapeTM.frame t,a,flag]) =
      PMF.pure (encodeTuple [ComparePhase.request (if flag = [] then t++pad else []) T,
        encodeKey (some a)]) := by
  have hl := h
  rw [PRFMAC.length_three,length_frame] at hl
  rw [packMachine,run_parseM _ (by unfold Reserved packRegs; decide) _ (finishReq_lf ..)
    (finishReq_cf ..) _ _ _ rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]
                                    rintro w (rfl|rfl|rfl) <;> simp [length_frame] <;> omega) h,
    pack_law _ _ _ _ _ _ (by omega) (by omega)]

theorem cost_packMachine (pad : List Bool) (T B : ℕ) : (packMachine pad T B).cost ≤
    KM*(B+3*(8*(B+1)+2)+8*(B+1)+pad.length+5*(B+pad.length)+T+
      5*B+2*(5*(2*(B+pad.length)+T+2)+2)+30)^2 := by
  apply (cost_parseM_le packRegs (finishReq_lf pad T B) (B+1) B).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [finishReq,packRegs,pcount,pcount_rdN,pcount_frmN,pcount_frmL,DHM.pcount_emitW,unary]
  <;> omega
end Foundations.NMAC.Forward
