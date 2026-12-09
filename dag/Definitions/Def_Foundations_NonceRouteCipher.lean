import Definitions.Def_Foundations_NonceRouteCipherWire
import Definitions.Def_Foundations_NonceSealEncrypt

namespace Foundations.NonceRouteCipher
open SigabaNeo SigabaNeo.Tape NonceSealTape GenericThresholdDec.Wires NonceRouteCipherWire

noncomputable def machine (N : ℕ) (M : NonceCipher.Params) (J : Impl NonceCipher.sig) (ke : List Bool) :=
  Carry.carry (prepareEncM N (NonceCipher.paramsWord M) ke) (decoded (J.machine NonceCipher.Alg.enc))
    (requestTagM N) (width N)

theorem law (N : ℕ) (M : NonceCipher.Params) (J : Impl NonceCipher.sig) (ke m d iv st : List Bool)
    (hm : m.length ≤ N) (hd : d.length ≤ N) (hi : iv.length ≤ N) (hs : st.length ≤ N)
    (hp : (NonceCipher.paramsWord M).length ≤ N) (hk : ke.length ≤ N)
    (ht : (J.machine NonceCipher.Alg.enc).time ≤ N) :
    (machine N M J ke).run (encodeTuple [m,d,iv,st]) =
      (NonceCipher.enc M J ke m iv).map (fun c =>
        encodeTuple [encodeTuple [encodeTuple [c,d],iv],encodeTuple [[true],c,st]]) := by
  have enc : (decoded (J.machine NonceCipher.Alg.enc)).run
      (encodeTuple [NonceCipher.paramsWord M,ke,m,iv]) = NonceCipher.enc M J ke m iv := by
    rw [decoded_run]; unfold NonceCipher.enc out1 Impl.run; rw [PMF.map_comp]; rfl
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _
    (prepareEnc_law N _ ke m d iv st hm hd hi hs hp hk)
    (by simp [GGM.length_encodeTuple',width]; omega),enc,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro c hh
  exact requestTag_law _ _ _ _ _ ((ElGamalR.length_out1_le J NonceCipher.Alg.enc _ _ c hh).trans ht) hd hi hs

def budget (N s : ℕ) :=
  NonceSealEncrypt.factor N * glueBudget N * (500000*s*NonceSealEncrypt.adapter N)

theorem cost (N : ℕ) (M : NonceCipher.Params) (J : Impl NonceCipher.sig) (ke : List Bool)
    (hm : (NonceCipher.paramsWord M).length ≤ N) (hk : ke.length ≤ N)
    (ht : (J.machine NonceCipher.Alg.enc).time ≤ N) :
    (machine N M J ke).cost ≤ budget N (J.machine NonceCipher.Alg.enc).cost := by
  have hx : (decoded (J.machine NonceCipher.Alg.enc)).cost ≤
      500000*(J.machine NonceCipher.Alg.enc).cost*NonceSealEncrypt.adapter N := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    apply (decode_cost _).trans
    unfold NonceSealEncrypt.adapter; gcongr
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor NonceSealEncrypt.factor
  rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) (glueBudget _)]
  gcongr
  · exact prepareEnc_cost _ _ _ hm hk
  · exact requestTag_cost _

end Foundations.NonceRouteCipher
