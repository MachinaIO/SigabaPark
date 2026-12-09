import Definitions.Def_Foundations_PKERandomization

/-! The §11.3.1 attacker's full transition table and worst-case clock have a
uniform polynomial bound in the implementation and transcript lengths. With
the lengths fixed, a claimed security level exceeding this budget is impossible. -/
namespace Foundations.PKE.ComparisonProbe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM MRoutine HashSignU
private noncomputable def fixed := 2+12+Nat.card (CQ (eqSpec (0:Fin 8) (ports tOut) 7).e ⊕ Bool)
theorem states (M : Machine) (q : W) (l L : ℕ) :
    (machine M q l L).states = machStates M + (prep q l).size + fixed := by
  change @Fintype.card _ (Fintype.ofFinite _) = _
  rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _),Nat.card_sum,Nat.card_sum,
    natCard_machPhase,Nat.card_sum,Nat.card_sum,natCard_queryPhase,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Prog.card_state]
  simp [fixed]; omega

theorem polynomial : ∃ K d : ℕ, ∀ (M : Machine) (q : W) (l L Z : ℕ), 1≤Z → M.cost≤Z →
    q.length≤Z → l≤Z → L≤Z → (machine M q l L).cost ≤ K*Z^d := by
  apply Exists.intro; apply Exists.intro
  intro M q l L Z hZ hM hq hl hL
  have hm := hM.trans (pv (Z := Z))
  have ht := ((GGMRoutine.time_le_cost' M).trans hM).trans (pv (Z := Z))
  have hk := ((GGMRoutine.tapes_le' M).trans hM).trans (pv (Z := Z))
  have hpow := ((GGMRoutine.pow_tapes_le' M).trans hM).trans (pv (Z := Z))
  have hl' := hl.trans (pv (Z := Z))
  have hq' := hq.trans (pv (Z := Z))
  have hL' := hL.trans (pv (Z := Z))
  have hp : (prep q l).pcount = 2*q.length+1+l+1 := by
    simp [prep,DHM.pcount_emitW,NMAC.ComparePhase.request]
  have lf : (prep q l).LoopFree := DHM.lf_emitW ..
  have sz := DHM.size_le_of_loopFree lf
  rw [hp] at sz
  have hs : (machine M q l L).states ≤ 20*M.cost^2+60*(2*q.length+1+l+1)+fixed := by
    rw [states]; exact Nat.add_le_add_right (Nat.add_le_add (machStates_le _) sz) _
  have hn : Nat.size (machine M q l L).states ≤ (machine M q l L).states := Nat.size_le.mpr Nat.lt_two_pow_self
  have hpT := timeBound_le_pcount _ lf M.time
  rw [hp] at hpT
  have he : 3^(mTapes M+8) = (3^M.tapes)*(3^M.tapes)*3^11 := by
    rw [show mTapes M+8 = M.tapes+M.tapes+11 by unfold mTapes; omega,pow_add,pow_add]
  unfold Machine.cost Machine.descLen Machine.entryBits
  change clock M q l L + 6*(machine M q l L).states*3^(mTapes M+8)*3^1*
    (4+4*(mTapes M+8)+4*1+Nat.size 1+Nat.size (machine M q l L).states) ≤ _
  rw [he]
  unfold clock tailTime cap queryTime mTapes
  simp only [NMAC.ComparePhase.request,List.length_append,MultiTapeTM.length_frame,List.length_replicate]
  repeat' first
    | with_reducible assumption
    | with_reducible apply (GGMRoutine.machTime_le' M).trans
    | with_reducible apply hn.trans
    | with_reducible apply hs.trans
    | with_reducible apply hpT.trans
    | with_reducible apply pb_pow
    | with_reducible apply pb_mul
    | with_reducible apply pb_add hZ
    | exact pc _

end Foundations.PKE.ComparisonProbe

namespace Foundations.PKE.Randomization
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog

def scale (p : Params) (I : Impl sig) (n : ℕ) :=
  let L := HybridRelay.viewCap p I
  let c := cost I
  let R := 500000*(GGMHM.KM*(L+(2*n+3)+1)^2)*(500000*c*(GGMHM.KM*(16*(c+1))^2))
  R+L+c+4*n+3

theorem uniform : ∃ K d : ℕ, ∀ (p : Params) (I : Impl sig) (m₀ m₁ : W),
    Correct p I → (I.machine Alg.enc).Deterministic → IsMsg p m₀ → IsMsg p m₁ →
    m₀.length=m₁.length → m₀≠m₁ → SemanticallySecure p I →
    2^p.secBits ≤ K*(scale p I m₀.length)^d := by
  obtain ⟨K,d,h⟩ := ComparisonProbe.polynomial
  refine ⟨K,d,fun p I m v hc hd hm hv hl hn hs => (threshold p I hc hd hm hv hl hn hs).trans ?_⟩
  apply h
  · dsimp [scale];omega
  · have lf : (appendP m).LoopFree := ⟨trivial,DHM.lf_emitW ..⟩
    have hp := GGMHM.cost_pM_le _ lf (HybridRelay.viewCap p I)
    have hc' : (appendP m).pcount = 2*m.length+3 := by simp [appendP,pcount,DHM.pcount_emitW]; omega
    rw [hc'] at hp
    have ha := (Machine.cost_andThenLin_le_mul (GGMHM.pM (appendP m) (HybridRelay.viewCap p I)) (HybridRelay.localEnc I)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (HybridRelay.localEnc_cost I))
    apply ha.trans
    dsimp [scale]; omega
  · simp [query,ElGamalR.length_encodeTuple,scale,hl];omega
  · dsimp [scale,cost];omega
  · dsimp [scale];omega

end Foundations.PKE.Randomization
