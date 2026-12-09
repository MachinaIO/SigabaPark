import Definitions.Def_Foundations_ShamirQuotient

/-! # Runtime scalar remainder for an arbitrary-width random offset
The restoring divider already used for Shamir extraction computes the
remainder and quotient simultaneously. Select its remainder output register.
-/
namespace Foundations.CurveRemainder
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP NumberKit ShamirQuotient

noncomputable def remainder (W : ℕ) := (XProg.prog (code W)).toMachineB (reg iA) (reg iREM) (2*W)
theorem rem_run (W R d : ℕ) (hR : R < 2^W) (hd : d < 2^W) (hp : 0 < d) :
    run (code W) (inputStore (reg iA) (toBits W R ++ toBits W d)) (reg iREM) =
      toBits (K W) (R%d) := by
  have hn : 2^(W+1) < 2^(K W) := Nat.pow_lt_pow_right (by decide) (by unfold K; omega)
  have h1 : 1 < 2^(W+1) := by rw [pow_succ]; have := Nat.two_pow_pos W; omega
  have hNL : ((base W) iN).length = K W := by simp (config := {decide := true}) [base,Function.update_apply]
  have hnV : val ((base W) iN) = modulus W := by simp (config := {decide := true}) [base,Function.update_apply,modulus,toBits_lt hn]
  have hsV : val ((base W) iS1) = 1 := by simp [base,toBits_lt (h1.trans hn)]
  have hmul : d*2^W < 2^(K W) := by
    apply (Nat.mul_lt_mul_of_pos_right hd (Nat.two_pow_pos W)).trans_le
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold K; omega)
  have hRV : R < 2^(K W) := hR.trans_le (Nat.pow_le_pow_right (by decide) (by unfold K; omega))
  have hi : DivI (setD (base W) (R,d*2^W,0)) := by
    constructor <;> simp (config := {decide := true}) [setD,base,Function.update_apply,modulus,
      toBits_lt hn,toBits_lt (h1.trans hn),toBits_lt (show 0 < 2^(K W) by positivity), h1]
    all_goals first | (intro h; have hh := congrArg List.length h; simp [K] at hh)
                    | (rw [← pow_succ']; apply Nat.pow_le_pow_right (by decide); unfold K; omega)
  have hx : BndD (base W) (R,d*2^W,0) := by
    simp [BndD,hNL,hnV,hRV,hmul,modulus]
  rw [code,run_seq,loaded W R d hR hd,division,run_divLoop _ _ _ hi hx (by rw [hnV]; exact Nat.two_pow_pos _),
    G_reg,Function.update_of_ne (by decide : iREM ≠ iCI),hnV,hsV,List.length_replicate,dStep_result _ _ _ _ _ hp hR]
  simp (config := {decide := true}) [setD,hNL,Function.update_apply]
theorem run_machine (W R d : ℕ) (hR : R < 2^W) (hd : d < 2^W) (hp : 0 < d) :
    (remainder W).run (toBits W R ++ toBits W d) = PMF.pure (toBits (K W) (R%d)) := by
  rw [remainder,XProg.run_toMachineB (.prog (code W)) (show (code W).WF from
    ⟨(flags W).2.2,wf_of_wfB (by decide)⟩),Kit.law_eq_run_flat_of_coinFree (.prog (code W))
    (coinFree_seq (flags W).2.1 (by rfl)),PMF.pure_map,List.take_of_length_le (by simp;omega)]
  exact congrArg PMF.pure (rem_run W R d hR hd hp)

private theorem move_count (i j : Fin NT) : ∀ W, (moveN i j W).pcount = 2*W+1
  | 0 => rfl
  | W+1 => by change 1+(1+(moveN i j W).pcount)=_; rw [move_count];omega

theorem cost (W : ℕ) : (remainder W).cost ≤ bound W := by
  have hlf := (flags W).1
  have hc : (load W).pcount ≤ count W := by
    simp [load,pcount,move_count,RSATDF.MRProg.pcount_emitW,K,count];omega
  have hng : division.NoGrow := rfl
  let cap := 2*W+1
  let m := lenBound (load W) cap
  have hm : m ≤ width W := by
    have := lenBound_le_pcount _ hlf cap
    dsimp [m,width,cap] at *; omega
  have ht := timeBound_le_pcount _ hlf cap
  have ht2 := ht.trans (Nat.mul_le_mul hc (by dsimp [width,cap]; omega : 2*(cap+(load W).pcount)+5 ≤ 2*width W+5))
  have ht' : timeBound (code W) cap ≤
      count W*(2*width W+5)+tbC division*(width W+1)^tbD division := by
    change timeBound (load W) cap + timeBound division m ≤ _
    apply Nat.add_le_add ht2
    exact (timeBound_le division hng m).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  have hl : lenBound (code W) cap ≤ width W := by
    change lenBound division m ≤ _
    rw [lenBound_eq division hng]; exact hm
  have hi : ∀ i, inputBound (reg iA) cap i ≤ cap := by
    intro i; simp [inputBound, Function.update_apply]; split <;> omega
  obtain ⟨h1,h2⟩ := Kit.xubp_prog (ubp_global (code W) cap) _ hi
  have htime : (remainder W).time ≤ (2*(2*W+1)+2) +
      (count W*(2*width W+5)+tbC division*(width W+1)^tbD division) + (2*width W+2) := by
    rw [remainder,XProg.time_toMachineB,XProg.totalTimeB]
    apply Nat.add_le_add (Nat.add_le_add_left (h1.trans ht') _)
    have hlen := (h2 (reg iREM)).trans hl
    dsimp only [cap] at hlen
    omega
  let ns := (code W).size+(2*W+3)+2
  have hs : ns ≤ states W := by
    have h := size_le_pcount _ hlf
    change (load W).size + division.size + (2*W+3) + 2 ≤ _
    unfold states; omega
  have hb : Machine.entryBits 47 ns 0 ≤ 192+states W := by
    have h : ns.size ≤ ns := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [Machine.entryBits]; omega
  have hd : (remainder W).descLen ≤ 6*states W*3^47*(192+states W) := by
    rw [remainder,XProg.descLen_toMachineB,XProg.card_state,XProg.size_prog]
    change 6*ns*3^47*3^0*Machine.entryBits 47 ns 0 ≤ _
    simp only [pow_zero,mul_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) hb
  change (remainder W).time+(remainder W).descLen ≤ _
  unfold bound
  omega

end Foundations.CurveRemainder
