import Definitions.Def_Foundations_Impl_GenericThresholdSig_ShareTape
import Definitions.Def_Foundations_Impl_GenericThresholdDec_KeyGen

/-! # Bounded adapters for the generic threshold decryption machines -/
namespace Foundations.GenericThresholdDec.Wires
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)

def dist : Dist7 (0:Fin 42) 41 2 3 4 5 6 := by constructor <;> decide
def decodeP (T : ℕ) : Prog 42 := dec1P 0 41 2 3 4 5 6 T
noncomputable def decodeM (T : ℕ) := boundedM (decodeP T) T
theorem decode_run (T : ℕ) (w : Word) (h : w.length ≤ T) :
    (decodeM T).run w = PMF.pure (StreamCipher.dec1 w) := by
  rw [decodeM,decodeP,run_boundedM _ (lf_dec1P ..) (cf_dec1P ..),List.take_of_length_le (by omega),
    run_dec1P dist _ _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) (by simpa [inputStore] using h)]
  simp [inputStore]

noncomputable def decoded (M : Machine) := M.andThenLin (decodeM M.time)

theorem decoded_run (M : Machine) (x : Word) : (decoded M).run x = (M.run x).map StreamCipher.dec1 := by
  rw [decoded,Machine.run_andThenLin,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw; exact decode_run M.time w (MLoop.length_le_time_of_mem_run M x w hw)

def emitP (tagged : Bool) (T : ℕ) : Prog 42 := if tagged then
  putW 1 [true] ⨾ mvL 1 0 T ⨾ frmN 41 1 (T+1) else frmN 41 0 T
theorem emit_shape (tagged : Bool) (T : ℕ) : (emitP tagged T).LoopFree ∧ (emitP tagged T).CoinFree := by
  cases tagged
  · exact ⟨lf_frmN ..,cf_frmN ..⟩
  · exact ⟨⟨loopFree_putW ..,lf_mvL ..,lf_frmN ..⟩,
      SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (cf_frmN ..))⟩
noncomputable def emitM (tagged : Bool) (T : ℕ) := boundedM (emitP tagged T) T
theorem emit_run (tagged : Bool) (T : ℕ) (w : Word) (h : w.length ≤ T) :
    (emitM tagged T).run w = PMF.pure (encodeTuple [if tagged then true::w else w]) := by
  rw [emitM,run_boundedM _ (emit_shape ..).1 (emit_shape ..).2,List.take_of_length_le (by omega)]
  cases tagged with
  | false =>
    change PMF.pure (run (frmN 41 0 T) (inputStore 0 w) 41) = _
    rw [run_frmN (by decide) T _ (by simpa [inputStore] using h)]
    simp [inputStore,encodeTuple_single]
  | true =>
    simp only [emitP,if_true,run_seq,run_putW,run_mvL (by decide : (1:Fin 42) ≠ 0)]
    rw [run_frmN (by decide) _ _ (by simp [inputStore,List.take_of_length_le h]; omega)]
    simp [inputStore,List.take_of_length_le h,encodeTuple_single]

private abbrev ck := KM + 6*3^42*65*241
theorem decode_cost (T : ℕ) : (decodeM T).cost ≤ ck*(20*(T+1))^2 := by
  apply (cost_boundedM_le _ (lf_dec1P ..) _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [decodeP,pcount_dec1P]; omega
theorem emit_cost (tagged : Bool) (T : ℕ) : (emitM tagged T).cost ≤ ck*(20*(T+1))^2 := by
  apply (cost_boundedM_le _ (emit_shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  cases tagged <;> simp [emitP,pcount,pcount_frmN,pcount_mvL,pcount_putW] <;> omega

end Foundations.GenericThresholdDec.Wires
