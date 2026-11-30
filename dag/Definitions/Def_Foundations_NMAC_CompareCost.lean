import Definitions.Def_Foundations_NMAC_CompareMachine
import Definitions.Def_Foundations_DH_Machines

/-! # Uniform cost of the NMAC two-query collision finder -/
namespace Foundations.NMAC.ComparePhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM
open Foundations.MRoutine Foundations.TidyRun Foundations.HashSignU

private noncomputable def fixed := Nat.card (CQ (eqSpec (left tOut) (right tOut) 0).e ⊕ Bool) +
  Nat.card (rejectP.State ⊕ Bool) + 25

theorem states_machine (M : Machine) (lim : ℕ) :
    (machine M lim).states = machStates M + (formatP M.time lim).size + fixed := by
  change @Fintype.card _ (Fintype.ofFinite _) = _
  rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _),Nat.card_sum,natCard_machPhase,Finite.card_option,Nat.card_sum,
    Nat.card_sum,Nat.card_sum,states_calls,Nat.card_eq_fintype_card,Prog.card_state]
  unfold fixed
  omega

theorem cost_uniform : ∃ c e : ℕ, ∀ (M : Machine) (lim Z : ℕ), 1 ≤ Z → M.cost ≤ Z → lim ≤ Z →
    (machine M lim).cost ≤ c*Z^e := by
  apply Exists.intro; apply Exists.intro
  intro M lim Z hZ hM hl
  have ht := ((GGMRoutine.time_le_cost' M).trans hM).trans (pv (Z := Z))
  have hk := ((GGMRoutine.tapes_le' M).trans hM).trans (pv (Z := Z))
  have hpow := ((GGMRoutine.pow_tapes_le' M).trans hM).trans (pv (Z := Z))
  have hm := hM.trans (pv (Z := Z))
  have hl' := hl.trans (pv (Z := Z))
  have hsize := DHM.size_le_of_loopFree (format_lf M.time lim)
  rw [format_count] at hsize
  have hst := states_machine M lim
  have hs : (machine M lim).states ≤ 20*M.cost^2+60*(26*M.time+2*lim+27)+fixed := by
    rw [hst]; gcongr
    exact machStates_le M
  have hNat : Nat.size (machine M lim).states ≤ (machine M lim).states :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have hpt := timeBound_le_pcount _ (format_lf M.time lim) (4*M.time+2)
  rw [format_count] at hpt
  have he : 3^(mTapes M+8) = (3^M.tapes)*(3^M.tapes)*3^11 := by
    rw [show mTapes M+8 = M.tapes+M.tapes+11 by unfold mTapes; omega,pow_add,pow_add]
  unfold Machine.cost Machine.descLen Machine.entryBits
  change machTime M + postTime M.time lim + 6*(machine M lim).states*3^(mTapes M+8)*3^1*
    (4+4*(mTapes M+8)+4*1+Nat.size 1+Nat.size (machine M lim).states) ≤ _
  rw [he]
  unfold postTime queryTime mTapes
  repeat' first
    | with_reducible assumption
    | with_reducible apply (GGMRoutine.machTime_le' M).trans
    | with_reducible apply hNat.trans
    | with_reducible apply hs.trans
    | with_reducible apply hpt.trans
    | with_reducible apply pb_pow
    | with_reducible apply pb_mul
    | with_reducible apply pb_add hZ
    | exact pc _

end Foundations.NMAC.ComparePhase
