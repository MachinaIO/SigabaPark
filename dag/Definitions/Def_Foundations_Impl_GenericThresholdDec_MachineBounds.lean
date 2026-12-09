import Definitions.Def_Foundations_Impl_GenericThresholdDec_Server
import Definitions.Def_Foundations_Impl_GenericThresholdDec_EncryptJobs

/-! # Determinism and polynomial bounds for threshold decryption adapters -/
namespace Foundations.GenericThresholdDec.MachineBounds
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)

theorem det_parse (ins : List (Fin 42)) (q : Prog 42) (h : q.CoinFree) (B N : ℕ) :
    (parseM ins q B N).Deterministic := by
  apply Kit.deterministic_machineC
  exact SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) h

theorem det_decoded (M : Machine) (h : M.Deterministic) : (Wires.decoded M).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ h
  exact deterministic_boundedM _ (cf_dec1P ..) _

theorem det_server (B n : ℕ) (b : PKE.Params) (E : Impl PKE.sig) : (Server.machine B n b E).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (det_parse _ _ (Server.shape ..).2 _ _)
  apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (det_decoded _ (E.deterministic _ (by decide))) _)
  exact det_parse _ _ (Authenticate.shape ..).2 _ _

theorem det_reconstruct (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (B : ℕ) : (Reconstruct.machine p S B).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (det_parse _ _ (Reconstruct.prep_shape ..).2 _ _)
  apply Carry.deterministic_andThenLin _ _ (det_decoded _ (S.deterministic _ (by decide)))
  exact deterministic_boundedM _ (Wires.emit_shape ..).2 _

theorem server_cost (B n : ℕ) (pw : Word) :
    (Server.prep B n pw).cost ≤ KM*(1000*(n+1)*(B+1)+pw.length)^2 := by
  apply (cost_parseM_le _ (Server.shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [Server.ins,Server.route,GenericThresholdSig.SelectTape.select,GenericThresholdSig.SelectTape.skip_count,
    pcount,pcount_rdN,pcount_frmL,pcount_putW]; nlinarith

theorem auth_cost (H : ℕ) : (Authenticate.machine H).cost ≤ KM*(300*(H+1))^2 := by
  apply (cost_parseM_le _ (Authenticate.shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [Authenticate.core,Authenticate.check,Authenticate.accept,Authenticate.reject,pcount,pcount_frmN,
    pcount_mvL,pcount_frmL,pcount_rdN,pcount_putW,GGM.length_encodeTuple'];omega

theorem recon_cost (p : ThresholdDec.Params) (B : ℕ) :
    (Reconstruct.prep p B).cost ≤ KM*(500*(p.t+1)*(B+1)+(SecretSharing.paramsWord words (sp p)).length)^2 := by
  apply (cost_parseM_le _ (Reconstruct.prep_shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  have h := Reconstruct.row_count B p.t
  simp [Reconstruct.ins,Reconstruct.prepP,pcount,pcount_frmL,pcount_putW];nlinarith

theorem jobs_cost (B n : ℕ) (pw : Word) :
    (EncryptJobs.machine B n pw).cost ≤ KM*(1000*(n+1)*(B+1)+pw.length)^2 := by
  apply (cost_parseM_le _ (EncryptJobs.shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  have h := EncryptRows.count_rows B n
  have g := GenericThresholdSig.ShareTape.count_code B B n
  have f := EtMR.pcount_keepP EncryptRows.regs
  have e : (encodeTuple (List.replicate n ([] : Word))).length = n := by
    clear h g
    induction n with
    | zero => simp [encodeTuple_nil]
    | succ n ih => simp [List.replicate_succ,encodeTuple_cons,ih]
  simp [EncryptJobs.ins,EncryptJobs.core,EncryptJobs.norm,pcount,pcount_putW,e]
  nlinarith

end Foundations.GenericThresholdDec.MachineBounds
