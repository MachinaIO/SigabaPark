import Definitions.Def_Foundations_NMAC_Tape

/-! # Loading the two HMAC key blocks

Two bitwise carry instructions XOR a copy of the key with each fixed pad.
The output is a two-key nest invocation with the original encoded message. -/

namespace Foundations.HMAC.PadMachine

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM Foundations.Cascade.Tape

theorem xor_eq (k pad : List Bool) (h : k.length = pad.length) :
    OTP.xorWord k pad = xorW k pad := by
  induction k generalizing pad with
  | nil => rfl
  | cons b k ih =>
    cases pad with
    | nil => simp at h
    | cons c p =>
      simp [xorW, OTP.xorWord_cons, ih p (by simpa using h)]

def prog (ip op : List Bool) (L : ℕ) : Prog 42 :=
  .prim (.copy 4 2) ⨾ NumberKit.emitW 5 ip ⨾ NumberKit.emitW 6 op ⨾
  .prim (.carry OTP.xorOp 2 5) ⨾ .prim (.carry OTP.xorOp 4 6) ⨾
  mvL 2 4 L ⨾ NumberKit.emitW 41 (encodeTuple [[]]) ⨾ frmN 41 2 L ⨾ frmN 41 3 L

noncomputable def mach (ip op : List Bool) (L : ℕ) := parseM loadRegs (prog ip op L) (L+1) L

theorem lf (ip op : List Bool) (L : ℕ) : (prog ip op L).LoopFree :=
  ⟨trivial,DHM.lf_emitW ..,DHM.lf_emitW ..,trivial,trivial,lf_mvL ..,DHM.lf_emitW ..,lf_frmN ..,lf_frmN ..⟩

theorem cf (ip op : List Bool) (L : ℕ) : (prog ip op L).CoinFree :=
  EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..)
    (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (by rfl)
    (EtMR.cf_seq2 (cf_mvL ..) (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..)
    (EtMR.cf_seq2 (cf_frmN ..) (cf_frmN ..))))))))

theorem det_mach (ip op : List Bool) (L : ℕ) : (mach ip op L).Deterministic :=
  Kit.deterministic_machineC (.prog (parseP loadRegs (prog ip op L) (L+1)))
    (EtMR.cf_seq2 (cf_rdL 0 39 (L+1) loadRegs) (cf ip op L)) _ _ _

theorem run_mach (ip op tag k msg : List Bool) (L : ℕ) (hi : k.length = ip.length)
    (ho : k.length = op.length) (hb : (encodeTuple [tag,k,msg]).length ≤ L) :
    (mach ip op L).run (encodeTuple [tag,k,msg]) =
      PMF.pure (encodeTuple [[],xorW k ip ++ xorW k op,msg]) := by
  have hh := hb
  rw [PRFMAC.length_three] at hh
  rw [mach, run_parseM _ (by unfold Reserved loadRegs; decide) _ (lf ..) (cf ..) _ _ _ rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl|rfl|rfl) <;> omega) hb]
  simp only [prog, run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_emitW 5, NumberKit.run_emitW 6, run_mvL (by decide),
    NumberKit.run_emitW, run_frmN (a := 2) (by decide) _ _ (by
      change (OTP.xorWord k ip ++ (OTP.xorWord k op).take L).length ≤ L
      simp; omega), run_frmN (a := 3) (by decide) _ _ (by change msg.length ≤ L; omega)]
  congr 1
  change ((([] ++ encodeTuple [[]]) ++ MultiTapeTM.frame (OTP.xorWord k ip ++
    (OTP.xorWord k op).take L)) ++ MultiTapeTM.frame msg) = _
  rw [List.take_of_length_le (show (OTP.xorWord k op).length ≤ L by simp; omega), xor_eq _ _ hi, xor_eq _ _ ho]
  simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]

theorem cost_mach (ip op : List Bool) (L : ℕ) :
    (mach ip op L).cost ≤ KM*(40*L+ip.length+op.length+60)^2 := by
  apply (cost_parseM_le _ (lf ip op L) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [loadRegs,prog,pcount,DHM.pcount_emitW,pcount_mvL,pcount_frmN,encodeTuple_cons,encodeTuple_nil]
  omega

end Foundations.HMAC.PadMachine
