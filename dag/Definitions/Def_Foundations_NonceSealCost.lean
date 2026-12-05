import Definitions.Def_Foundations_NonceSealImpl

namespace Foundations.NonceSealCost
open SigabaNeo NonceSealTape NonceSealImpl NonceSealEncrypt GenericThresholdDec.Wires

def openCost (B N e dc vm : ℕ) (lens : Finset ℕ) :=
  let G := width N
  let last := factor G*glueBudget G*(500000*vm*adapter N)
  500000*NonceOpenNormalize.budget B e*(500000*NonceOpenAdmission.budget N lens*(factor N*last*(500000*dc*adapter N)))

theorem decryption (B N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (he : E.keyLen ≤ N) (hE : (NonceCipher.paramsWord E).length ≤ N) (hM : (NonceMAC.paramsWord M).length ≤ N)
    (hc : (I.machine NonceCipher.Alg.dec).time ≤ N) (ht : (J.machine NonceMAC.Alg.verify).time ≤ N) :
    (NonceOpenDecrypt.machine B N E I M J).cost ≤ openCost B N E.keyLen
      (I.machine NonceCipher.Alg.dec).cost (J.machine NonceMAC.Alg.verify).cost M.msgLens := by
  have hd (A : Machine) (h : A.time ≤ N) : (decoded A).cost ≤ 500000*A.cost*adapter N := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    apply (decode_cost A.time).trans
    unfold adapter; gcongr
  have carry (G : ℕ) (P A Q : Machine) (q : ℕ) (hp : P.cost ≤ glueBudget G) (hq : Q.cost ≤ q) :
      (Carry.carry P A Q (width G)).cost ≤ factor G*q*A.cost := by
    apply (Carry.cost_carry_le ..).trans
    unfold Carry.carryFactor factor
    rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) q]
    gcongr
  have hf := (carry _ _ _ _ _ (NonceOpenTape.swap_cost (width N)) (NonceOpenVerdict.cost (width N))).trans
    (Nat.mul_le_mul_left _ (hd _ ht))
  have hb := (carry _ _ _ _ _ (NonceOpenTape.prepare_cost N _ _ _ hE hM he) hf).trans
    (Nat.mul_le_mul_left _ (hd _ hc))
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceOpenNormalize.cost B E.keyLen)) ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceOpenAdmission.cost N M.msgLens)) hb)))

def total (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :=
  let N := limit p E M I J
  let B := packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time
  NonceSealEncrypt.budget N (I.machine NonceCipher.Alg.enc).cost (J.machine NonceMAC.Alg.sign).cost +
    openCost B N E.keyLen (I.machine NonceCipher.Alg.dec).cost (J.machine NonceMAC.Alg.verify).cost M.msgLens

theorem impl_cost (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :
    AEAD.cost (impl p E I M J) ≤ total p E I M J := by
  let N := limit p E M I J
  let B := packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time
  have hh : AEAD.cost (impl p E I M J) = (NonceSealEncrypt.machine N E I M J).cost +
      (NonceOpenDecrypt.machine B N E I M J).cost := by
    simp only [AEAD.cost,machine_enc,machine_dec,Machine.cost,B,N]
    omega
  rw [hh]
  apply Nat.add_le_add
  · apply NonceSealEncrypt.cost
    all_goals simp only [N,limit,NonceCipher.cost,NonceMAC.cost]; omega
  · apply decryption
    all_goals simp only [N,limit,NonceCipher.cost,NonceMAC.cost]; omega

end Foundations.NonceSealCost
