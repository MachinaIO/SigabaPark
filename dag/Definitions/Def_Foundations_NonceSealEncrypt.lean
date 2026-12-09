import Definitions.Def_Foundations_NonceSealTape
import Definitions.Def_Foundations_ElGamal_Reduction

namespace Foundations.NonceSealEncrypt
open SigabaNeo NonceSealTape GenericThresholdDec.Wires

noncomputable def finish (N : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :=
  Carry.carry (secondM N (NonceMAC.paramsWord M)) (decoded (J.machine NonceMAC.Alg.sign)) (lastM N) (width N)

noncomputable def machine (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :=
  Carry.carry (firstM N E.keyLen (NonceCipher.paramsWord E)) (decoded (I.machine NonceCipher.Alg.enc))
    (finish N M J) (width N)

theorem law (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ap ke km m d iv : W) (he : ke.length = E.keyLen) (hap : ap.length ≤ N)
    (hke : ke.length ≤ N) (hkm : km.length ≤ N) (hm : m.length ≤ N) (hd : d.length ≤ N) (hi : iv.length ≤ N)
    (hE : (NonceCipher.paramsWord E).length ≤ N) (hM : (NonceMAC.paramsWord M).length ≤ N)
    (hc : (I.machine NonceCipher.Alg.enc).time ≤ N) (ht : (J.machine NonceMAC.Alg.sign).time ≤ N) :
    (machine N E I M J).run (encodeTuple [ap,ke++km,m,d,iv]) =
    (AssociatedEtMHost.encrypt E I M J ke km m d iv).map (fun w => encodeTuple [w]) := by
  have enc : (decoded (I.machine NonceCipher.Alg.enc)).run (encodeTuple [NonceCipher.paramsWord E,ke,m,iv]) =
      NonceCipher.enc E I ke m iv := by
    rw [decoded_run]; unfold NonceCipher.enc out1 Impl.run; rw [PMF.map_comp]; rfl
  have sign (c : W) : (decoded (J.machine NonceMAC.Alg.sign)).run
      (encodeTuple [NonceMAC.paramsWord M,km,encodeTuple [c,d],iv]) =
      NonceMAC.sign M J km (encodeTuple [c,d]) iv := by
    rw [decoded_run]; unfold NonceMAC.sign out1 Impl.run; rw [PMF.map_comp]; rfl
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _ (first_law N E.keyLen _ ap ke km m d iv he hap hke hkm hm hd hi hE)
    (by simp [GGM.length_encodeTuple',width]; omega),enc,AssociatedEtMHost.encrypt,PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro c hh
  have hc' := (ElGamalR.length_out1_le I NonceCipher.Alg.enc _ _ c hh).trans hc
  rw [finish,Carry.run_carry_tuple _ _ _ _ _ _ _ (second_law N _ c km d iv hc' hkm hd hi hM)
    (by simp [GGM.length_encodeTuple',width]; omega),sign,PMF.map_comp,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro t hh
  exact last_law N t c ((ElGamalR.length_out1_le J NonceMAC.Alg.sign _ _ t hh).trans ht) hc'

def adapter (N : ℕ) := (GGMHM.KM + 6*3^42*65*241)*(20*(N+1))^2
def factor (N : ℕ) := 250000000000*glueBudget N*Carry.onFirstFactor (width N)
def budget (N c s : ℕ) := factor N*(factor N*glueBudget N*(500000*s*adapter N))*(500000*c*adapter N)

theorem cost (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (he : E.keyLen ≤ N) (hE : (NonceCipher.paramsWord E).length ≤ N) (hM : (NonceMAC.paramsWord M).length ≤ N)
    (hc : (I.machine NonceCipher.Alg.enc).time ≤ N) (ht : (J.machine NonceMAC.Alg.sign).time ≤ N) :
    (machine N E I M J).cost ≤ budget N (I.machine NonceCipher.Alg.enc).cost (J.machine NonceMAC.Alg.sign).cost := by
  have hd (A : Machine) (h : A.time ≤ N) : (decoded A).cost ≤ 500000*A.cost*adapter N := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    apply (decode_cost A.time).trans
    unfold adapter; gcongr
  have carry (P A Q : Machine) (q : ℕ) (hp : P.cost ≤ glueBudget N) (hq : Q.cost ≤ q) :
      (Carry.carry P A Q (width N)).cost ≤ factor N*q*A.cost := by
    apply (Carry.cost_carry_le ..).trans
    unfold Carry.carryFactor factor
    rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) q]
    gcongr
  have hf := (carry _ _ _ _ (second_cost N _ hM) (last_cost N)).trans
    (Nat.mul_le_mul_left _ (hd _ ht))
  exact (carry _ _ _ _ (first_cost N _ _ hE he) hf).trans (Nat.mul_le_mul_left _ (hd _ hc))

end Foundations.NonceSealEncrypt
