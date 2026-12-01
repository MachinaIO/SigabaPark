import Definitions.Def_Foundations_MACChallengeIDSubmit
import Definitions.Def_Foundations_MACChallengeIDCachedCost

/-! # Terminal submission after cache isolation in the real MAC game -/
namespace Foundations.MACChallengeIDTerminalGame
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDFirstWitnessTape (savedWord)
open SigChallengeIDFinishPrimitive (Saved)
open VerificationReplay (Signed)

noncomputable def adv (p : MAC.Params) (J : Impl MAC.sig) (cut : ℕ) (A : Machine 2) :=
  let L := (J.machine MAC.Alg.sign).time
  MACChallengeIDSubmit.machine (MACChallengeIDCachedMachine.machine A L cut) (L+1)

theorem experiment (p : MAC.Params) (J : Impl MAC.sig) (cut : ℕ) (A : Machine 2) :
    MAC.vqExp p J (adv p J cut A) =
      (uniformWord p.keyLen).bind fun k =>
        (A.runWith (MACChallengeIDCachedMachine.oracle (MAC.vqOracle p J k) cut)
          (MAC.paramsWord p) ([],[],false)).bind fun r =>
          (MAC.vqOracle p J k (1,r.1) r.2.2).map fun y => y.2.2 := by
  rw [adv,MACChallengeIDSubmit.experiment]
  congr 1
  funext k
  rw [MACChallengeIDCachedMachine.run _ _ _ _ (MACChallengeIDCachedGame.sign_length p J k),
    PMF.bind_map,PMF.map_bind]
  rfl

theorem candidate (p : MAC.Params) (J : Impl MAC.sig) (k : W) (saved : Saved) (state : Signed × Bool) :
    (MAC.vqOracle p J k (1,savedWord saved) state).map (fun y => y.2.2) =
      match saved with
      | none => PMF.pure state.2
      | some (c,z) => (MAC.vqOracle p J k (MAC.verifyOp,encodeTuple [c,z]) state).map fun y => y.2.2 := by
  cases saved with
  | none =>
    have parse : decodeArgs 2 ([] : W)=none := by
      have e := SigChallengeIDRequestPacket.parser []
      exact e.trans (if_neg (by decide))
    simp (config:={decide:=true}) [savedWord,MAC.vqOracle,MAC.signOp,parse]
  | some v => rfl

open MACChallengeIDSubmit (channel driver ports)
open RejectionForward (prepCount cap work)
def unitBound (T L : ℕ) :=
  work (prepCount T L) (cap T L 0) + MRoutine.queryTime T L + work 3 (cap T L 0) +
    60*(prepCount T L+3)+12

theorem cost (A : Machine 2) (L : ℕ) :
    let T := (driver A).time
    (MACChallengeIDSubmit.machine A L).cost≤HashSignS.factK 3 2 (3^3+1)*(1+L+6*unitBound T L)^20*
      (30*(2*(A.time+2)^2*A.cost)) := by
  intro T
  let H := ports T L
  let Y := 1+L+6*unitBound T L
  have hy : 1≤Y := by dsimp [Y];omega
  have big : Y≤(3^3+1)*Y^4 := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have loc (i : Fin 3) : (H i).time≤unitBound T L ∧ Fintype.card (H i).State≤unitBound T L := by
    have h := ThresholdForwardCall.resources (channel i) T L 0
    exact ⟨h.1.trans (by unfold unitBound;omega),h.2.trans (by unfold unitBound;omega)⟩
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (loc i).1)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (loc i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht hs
  have factor := HashSignS.factor_gen H _ L 0 (3^3+1) Y hy
    ((show _≤Y by dsimp [Y];omega).trans big)
    ((show (∑ i,(H i).time)≤Y by dsimp [Y];omega).trans big)
    ((show L≤Y by dsimp [Y];omega).trans big) (by omega)
    (by have := Nat.one_le_pow 4 Y hy;nlinarith)
  have d := (OutQ.cost_outQuery_le (ThresholdOracleClock.machine A) 1).trans
    (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A))
  exact (InlineFwd.cost_fwdMachine_le H (driver A) [] _ _).trans (Nat.mul_le_mul factor d)

end Foundations.MACChallengeIDTerminalGame
