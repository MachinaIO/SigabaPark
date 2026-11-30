import Definitions.Def_Foundations_BezoutInverseMachine
import Definitions.Def_Foundations_RSATDF_GenFinCost

/-! # Reading the gcd from the extended Euclidean tape machine
The register containing the final Euclidean remainder exposes a proper factor
whenever a positive encoded message base below the modulus is a nonunit. -/

namespace Foundations.RSAHashGCD
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog ModArith
open RSATDF.MRProg RSATDF.InvModP

private theorem main_gcd (W a N : ℕ) (hN1 : 1 < N) (hNW : N < 2 ^ W) (haW : a < 2 ^ W)
    (r : Regs) (h : Start W a N r) :
    run RSATDF.InvModP.main (G r) (reg iR0) = toBits (2*W+2) (a.gcd N) := by
  have hb := h.blank
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨bX, bU, bE, bREM, bD, bTT, bCI, bQ, bR0, bR1, bS0, bS1, bNM1, bCO⟩ := hb
  have hWL : 2 ^ W ≤ 2 ^ (2 * W + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNL : N < 2 ^ (2 * W + 2) := lt_of_lt_of_le hNW hWL
  have vN : val (r iN) = N := by rw [h.n, toBits_lt hNL]
  have vONE : val (r iONE) = 1 := by rw [h.one, toBits_lt (by omega)]
  have lN : (r iN).length = 2 * W + 2 := by rw [h.n, length_toBits]
  have hN2 : 2 * val (r iN) ≤ 2 ^ (r iN).length := by
    rw [vN, lN]; exact (Nat.mul_le_mul_left 2 hNW.le).trans (two_pow_le_L W)
  have hN0 : r iN ≠ [] := by intro h0; rw [h0] at lN; simp at lN
  simp only [RSATDF.InvModP.main, run_seq]
  rw [run_subR _ uSb_NM1_inj rfl rfl rfl (uSb_hi _ _ _) _ (by rw [h.n, h.one]; simp), run_cpR,
    run_mulR _ uMl_R1_inj rfl rfl rfl rfl (uMl_hi _ _ _ _) _
      (by simp (config := {decide := true}) [Function.update_apply, h.one, lN])
      (by simp (config := {decide := true}) [Function.update_apply, hN0])
      (by simp (config := {decide := true}) [Function.update_apply, vONE, vN]; omega)
      (by simp (config := {decide := true}) [Function.update_apply, hN2]),
    run_cpR, run_cpR, run_cpR]
  simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
    not_false_eq_true]
  set R1 := Function.update (Function.update (Function.update (Function.update (Function.update r
    iNM1 (subW (r iN) (r iONE))) iR0 (r iN)) iR1 (mulModW (r iN) (r iONE) (r iA))) iS0 (r iZERO))
    iS1 (r iONE) with hR1
  have f : ∀ j : Fin NR, j ≠ iNM1 → j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → R1 j = r j := by
    intro j h1 h2 h3 h4 h5; simp [hR1, Function.update_apply, h1, h2, h3, h4, h5]
  have rN : R1 iN = r iN := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have vA : val (r iA) = a := by rw [h.a, toBits_lt (lt_of_lt_of_le haW hWL)]
  have vR1 : val (mulModW (r iN) (r iONE) (r iA)) = a % N := by
    rw [val_mulModW _ _ (by omega), vONE, vA, vN, one_mul]
  have hvals : valsE R1 = (N, a % N, 0, 1) := by
    simp (config := {decide := true}) only [valsE, hR1, Function.update_apply, if_true, if_false]
    simp (config := {decide := true})
    rw [vN, vR1, h.zero, h.one, toBits_lt (by positivity), toBits_lt (by omega)]
    simp
  have hLI : LoopI W a R1 := by
    refine ⟨?_, by rw [hvals, rN, vN]; exact eInv_init hN1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try rw [f _ (by decide) (by decide) (by decide) (by decide) (by decide)])
    exacts [bX, bU, bE, bREM, bD, bTT, bCI, bQ, lN, hN0, vN ▸ hNW, h.zero,
      by simp (config := {decide := true}) [hR1, Function.update_apply]
         exact word_eq (by rw [length_subW, lN]) (by rw [val_subW_of_le (by rw [h.n, h.one]; simp)
           (by rw [vONE, vN]; omega), vN, vONE]),
      h.cw, h.cw1,
      by simp (config := {decide := true}) [hR1, Function.update_apply, lN],
      by simp (config := {decide := true}) [hR1, Function.update_apply, lN, length_mulModW],
      by simp (config := {decide := true}) [hR1, Function.update_apply, h.zero],
      by simp (config := {decide := true}) [hR1, Function.update_apply, h.one]]
  rw [run_euLoop W a R1 hLI, hvals, rN, vN, lN]
  set st := (eStep N)^[2 * W + 2] (N, a % N, 0, 1) with hst
  have hE : EInv N a st := eInv_iter _ (eInv_init hN1)
  obtain ⟨hg, hc, hs0⟩ := eStep_result (a := a) hN1 hNW
  rw [← hst] at hg hc hs0
  set F := Function.update (setE R1 st) iCO [] with hF
  have ff : ∀ j : Fin NR, j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → j ≠ iCO → F j = R1 j := by
    intro j h1 h2 h3 h4 h5; simp [hF, setE, Function.update_apply, h1, h2, h3, h4, h5]
  have fR0 : F iR0 = toBits (2 * W + 2) st.1 := by
    simp (config := {decide := true}) [hF, setE, Function.update_apply, rN, lN]
  have fS0 : F iS0 = toBits (2 * W + 2) st.2.2.1 := by
    simp (config := {decide := true}) [hF, setE, Function.update_apply, rN, lN]
  have fONE : F iONE = r iONE := by
    rw [ff _ (by decide) (by decide) (by decide) (by decide) (by decide),
      f _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have fr : ∀ j : Fin NR, j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → j ≠ iCO → j ≠ iNM1 → F j = r j :=
    fun j h1 h2 h3 h4 h5 h6 => by rw [ff j h1 h2 h3 h4 h5, f j h6 h1 h2 h3 h4]
  have hst1 : st.1 < 2 ^ (2 * W + 2) := lt_of_le_of_lt hE.le hNL
  rw [run_eqInto iFLAG iR0 iONE uLt_QRO_inj uLt_QOR_inj (by decide) (by decide) (by decide)
    (by decide) (by decide) F
    (by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bQ)
    (by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.t1)
    (by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.f1)
    (by rw [fR0, fONE, h.one]; simp)
    (by rw [fR0]; intro h0; have := congrArg List.length h0; simp at this)]
  rw [run_cpR, run_cpR, run_cpR]
  simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
    not_false_eq_true]
  have fCW : F iCW = r iCW := fr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  rw [run_loopR iCI pushBody pushStep (fun _ => True) (fun r _ => run_pushBody r) pushStep_cnt
    (fun _ _ _ => trivial) (fun _ _ => trivial) (F iCW) _ trivial,
    pushStep_iter (F iCW) (F iS0) _ _ (by simp (config := {decide := true}) [Function.update_apply])
      (by simp (config := {decide := true}) [Function.update_apply]), run_clrR]
  simp (config := {decide := true}) only [G_reg,Function.update_of_ne,ne_eq,
    not_false_eq_true]
  rw [fR0,hg]

theorem gcd_reg (W a N : ℕ) (ha : a < 2^W) (hN : N<2^W) (hn : 1<N) :
    run (invProg W) (Function.update (inputStore (reg iA) (toBits W a)) (reg iN) (toBits W N))
      (reg iR0) = toBits (2*W+2) (a.gcd N) := by
  rw [input_eq]
  simp only [invProg,RSATDF.InvModP.pre,run_seq]
  rw [run_emitR,run_emitR,run_emitR,run_emitR,run_emitR,run_emitR,run_emitR,run_emitR]
  apply main_gcd W a N hn hN ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [Function.update_self, Function.update_of_ne, ne_eq,
      not_false_eq_true, List.nil_append, List.length_replicate]
  · exact widen_eq ha
  · exact widen_eq hN
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp (config := {decide := true})

open BezoutInverseMachine (program prefixP readOperand count width states bound)

noncomputable def machine (W : ℕ) : Machine :=
  (XProg.prog (program W)).toMachineB (reg iN) (reg iR0) (2*W)

theorem run_machine (W a N : ℕ) (ha : a<2^W) (hN : N<2^W) (hn : 1<N) :
    (machine W).run (toBits W a ++ toBits W N) = PMF.pure (toBits (2*W+2) (a.gcd N)) := by
  rw [machine, XProg.run_toMachineB (.prog (program W)) (BezoutInverseMachine.wf W), Kit.law_eq_run_flat_of_coinFree (.prog (program W)) (BezoutInverseMachine.cf W),
    PMF.pure_map, List.take_of_length_le (by simp; omega)]
  change PMF.pure (run RSATDF.InvModP.main (run (RSATDF.InvModP.pre W) (run (readOperand W)
    (inputStore (reg iN) (toBits W a ++ toBits W N)))) (reg iR0)) = _
  have hne : reg iA ≠ reg iN := by decide
  have hl : run (readOperand W) (inputStore (reg iN) (toBits W a ++ toBits W N)) =
      Function.update (inputStore (reg iA) (toBits W a)) (reg iN) (toBits W N) := by
    rw [readOperand, NumberKit.run_moveN hne]
    have t : (toBits W a ++ toBits W N).take W = toBits W a := by
      simpa using (List.take_append_length (l₁ := toBits W a) (l₂ := toBits W N))
    have d : (toBits W a ++ toBits W N).drop W = toBits W N := by
      simpa using (List.drop_append_length (l₁ := toBits W a) (l₂ := toBits W N))
    funext i
    by_cases h : i = reg iN
    · subst i; simp [inputStore,d]
    by_cases h' : i = reg iA
    · subst i; simp [inputStore,h,t]
    · simp [inputStore,h,h']
  rw [hl]
  exact congrArg PMF.pure (gcd_reg W a N ha hN hn)

theorem cost (W : ℕ) : (machine W).time + (machine W).descLen ≤ bound W := by
  have hlf : (prefixP W).LoopFree := ⟨RSATDF.Gen.lf_moveN' .., RSATDF.InvModP.loopFree_pre W⟩
  have hc : (prefixP W).pcount = count W := by
    simp [prefixP,pcount,readOperand,RSATDF.Gen.pcount_moveN',RSATDF.InvModP.pcount_pre,count]; omega
  let cap := 2*W+1
  let m := lenBound (prefixP W) cap
  have hm : m ≤ width W := by
    simpa [m,width,cap,hc] using lenBound_le_pcount _ hlf cap
  have ht := timeBound_le_pcount _ hlf cap
  rw [hc] at ht
  have ht' : timeBound (program W) cap ≤
      count W*(2*width W+5)+tbC RSATDF.InvModP.main*(width W+1)^tbD RSATDF.InvModP.main := by
    change timeBound (prefixP W) cap + timeBound RSATDF.InvModP.main m ≤ _
    apply Nat.add_le_add ht
    exact (timeBound_le RSATDF.InvModP.main RSATDF.InvModP.noGrow_main m).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  have hl : lenBound (program W) cap ≤ width W := by
    change lenBound RSATDF.InvModP.main m ≤ _
    rw [lenBound_eq RSATDF.InvModP.main RSATDF.InvModP.noGrow_main]; exact hm
  have hi : ∀ i, inputBound (reg iN) cap i ≤ cap := by
    intro i; simp [inputBound, Function.update_apply]; split <;> omega
  obtain ⟨h1,h2⟩ := Kit.xubp_prog (ubp_global (program W) cap) _ hi
  have htime : (machine W).time ≤ (2*(2*W+1)+2) +
      (count W*(2*width W+5)+tbC RSATDF.InvModP.main*(width W+1)^tbD RSATDF.InvModP.main) + (2*width W+2) := by
    rw [machine,XProg.time_toMachineB,XProg.totalTimeB]
    apply Nat.add_le_add (Nat.add_le_add_left (h1.trans ht') _)
    have hlen := (h2 (reg iR0)).trans hl
    dsimp only [cap] at hlen
    omega
  let ns := (program W).size+(2*W+3)+2
  have hs : ns ≤ states W := by
    have h := size_le_pcount _ hlf
    rw [hc] at h
    change (prefixP W).size + RSATDF.InvModP.main.size + (2*W+3) + 2 ≤ _
    unfold states; omega
  have hb : Machine.entryBits 47 ns 0 ≤ 192+states W := by
    have h : ns.size ≤ ns := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [Machine.entryBits]; omega
  have hd : (machine W).descLen ≤ 6*states W*3^47*(192+states W) := by
    rw [machine,XProg.descLen_toMachineB,XProg.card_state,XProg.size_prog]
    change 6*ns*3^47*3^0*Machine.entryBits 47 ns 0 ≤ _
    simp only [pow_zero,mul_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) hb
  unfold bound
  omega

end Foundations.RSAHashGCD
