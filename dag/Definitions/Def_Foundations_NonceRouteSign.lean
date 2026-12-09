import Definitions.Def_Foundations_NonceRouteReply

namespace Foundations.NonceRouteSign
open SigabaNeo SigabaNeo.Tape NonceSealTape GenericThresholdDec.Wires NonceRoutePacket

noncomputable def machine (N : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : List Bool) :=
  Carry.carry (prepareSignM N (NonceMAC.paramsWord M) km) (decoded (J.machine NonceMAC.Alg.sign))
    (NonceRouteReply.machine N) (width N)

theorem law (N : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km c flag d iv st : List Bool)
    (hc : c.length ≤ N) (hf : flag.length ≤ N) (hd : d.length ≤ N) (hi : iv.length ≤ N)
    (hs : st.length ≤ N) (hm : (NonceMAC.paramsWord M).length ≤ N) (hk : km.length ≤ N)
    (ht : (J.machine NonceMAC.Alg.sign).time ≤ N) :
    (machine N M J km).run (encodeTuple [c,flag,d,iv,st]) =
      (NonceMAC.sign M J km (encodeTuple [c,d]) iv).map
        (fun t => encodeTuple [if Tape.hd flag then encodeTuple [c,t] else [],st]) := by
  have sign : (decoded (J.machine NonceMAC.Alg.sign)).run
      (encodeTuple [NonceMAC.paramsWord M,km,encodeTuple [c,d],iv]) =
      NonceMAC.sign M J km (encodeTuple [c,d]) iv := by
    rw [decoded_run]; unfold NonceMAC.sign out1 Impl.run; rw [PMF.map_comp]; rfl
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _
    (prepareSign_law N _ km c flag d iv st hc hf hd hi hs hm hk)
    (by simp [GGM.length_encodeTuple',width]; omega),sign,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro t hh
  exact NonceRouteReply.law _ _ _ _ _ ((ElGamalR.length_out1_le J NonceMAC.Alg.sign _ _ t hh).trans ht) hf hc hs

def budget (N s : ℕ) :=
  NonceSealEncrypt.factor N * glueBudget N * (500000*s*NonceSealEncrypt.adapter N)

theorem cost (N : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : List Bool)
    (hm : (NonceMAC.paramsWord M).length ≤ N) (hk : km.length ≤ N)
    (ht : (J.machine NonceMAC.Alg.sign).time ≤ N) :
    (machine N M J km).cost ≤ budget N (J.machine NonceMAC.Alg.sign).cost := by
  have hx : (decoded (J.machine NonceMAC.Alg.sign)).cost ≤
      500000*(J.machine NonceMAC.Alg.sign).cost*NonceSealEncrypt.adapter N := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    apply (decode_cost _).trans
    unfold NonceSealEncrypt.adapter; gcongr
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor NonceSealEncrypt.factor
  rw [Nat.mul_right_comm _ (Carry.onFirstFactor _) (glueBudget _)]
  gcongr
  · exact prepareSign_cost _ _ _ hm hk
  · exact NonceRouteReply.cost _

end Foundations.NonceRouteSign
