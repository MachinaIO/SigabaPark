import Definitions.Def_Foundations_SchnorrID_SimNSim

/-!
# Schnorr identification: the simulated step of the impersonator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
`sim_step`: an ordinary step of `A` is one step of the closed simulator `SimN.simN`, from the
embedding `emb` (`Def_Foundations_SchnorrID_SimNSim`) to the embedding of `A`'s next
configuration; `sim_query`: a query step of `A` is one step to the embedding in the state
`qNext`. Both with the coin `ob.getD b'` (the stored coin of `A`'s first step, or the step's own).
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {x y : List Bool}

/-! ### Evaluation on each tape -/

section Eval

variable (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (L : List Bool)
  (Fc Fa : ℤ → Option Bool) (pc pa : ℤ)

theorem embF_wk (i : Fin (nT A.tapes)) (h : i.val < A.tapes) :
    embF cA L Fc Fa i = cA.tapes.workTapes ⟨i.val, h⟩ := by simp [embF, h]

theorem embP_wk (i : Fin (nT A.tapes)) (h : i.val < A.tapes) :
    embP cA pc pa i = cA.tapes.workTapePos ⟨i.val, h⟩ := by simp [embP, h]

theorem embF_trk : embF cA L Fc Fa (tTrk A.tapes) = fun _ => none := by
  simp [embF, tTrk, tInp, tFlg, tBuf, tChl, tAns, Fin.ext_iff]

theorem embP_trk : embP cA pc pa (tTrk A.tapes) = 0 := by
  simp [embP, tTrk, tInp, tBuf, tChl, tAns, Fin.ext_iff]

theorem embF_inp : embF cA L Fc Fa (tInp A.tapes) = mirT L := by
  simp [embF, tInp]

theorem embP_inp : embP cA pc pa (tInp A.tapes) = 1 - (cA.tapes.inputPos.val : ℤ) := by
  simp [embP, tInp]

theorem embF_flg : embF cA L Fc Fa (tFlg A.tapes) = Compose.flagTape := by
  simp [embF, tFlg, tInp, Fin.ext_iff]

theorem embP_flg : embP cA pc pa (tFlg A.tapes) = 0 := by
  simp [embP, tFlg, tInp, tBuf, tChl, tAns, Fin.ext_iff]

theorem embF_buf : embF cA L Fc Fa (tBuf A.tapes) = tapeOfList (cA.channels 2).queryBuffer := by
  simp [embF, tBuf, tInp, tFlg, Fin.ext_iff]

theorem embP_buf : embP cA pc pa (tBuf A.tapes) = (cA.channels 2).queryBuffer.length := by
  simp [embP, tBuf, tInp, Fin.ext_iff]

theorem embF_chl : embF cA L Fc Fa (tChl A.tapes) = Fc := by
  simp [embF, tChl, tInp, tFlg, tBuf, Fin.ext_iff]

theorem embP_chl : embP cA pc pa (tChl A.tapes) = pc := by
  simp [embP, tChl, tInp, tBuf, Fin.ext_iff]

theorem embF_ans : embF cA L Fc Fa (tAns A.tapes) = Fa := by
  simp [embF, tAns, tInp, tFlg, tBuf, tChl, Fin.ext_iff]

theorem embP_ans : embP cA pc pa (tAns A.tapes) = pa := by
  simp [embP, tAns, tInp, tBuf, tChl, Fin.ext_iff]

end Eval

section EvalW

variable (a : Turing.Action A.tapes Bool (Fin A.states)) (s : Option Bool) (sd : Bool)
  (s2 : Option Bool) (m1 : SignType) (live : Bool)

theorem simW_wk (i : Fin (nT A.tapes)) (h : i.val < A.tapes) :
    simW a s sd s2 m1 live i = a.workTapes ⟨i.val, h⟩ := by simp [simW, h]

theorem simW_trk : simW a s sd s2 m1 live (tTrk A.tapes) = (none, 0) := by
  simp [simW, tTrk, tInp, tBuf, tAns, Fin.ext_iff]

theorem simW_inp : simW a s sd s2 m1 live (tInp A.tapes) = (none, inpMove a.inputTape s sd) := by
  simp [simW, tInp]

theorem simW_flg : simW a s sd s2 m1 live (tFlg A.tapes) = (none, 0) := by
  simp [simW, tFlg, tInp, tBuf, tAns, Fin.ext_iff]

theorem simW_buf :
    simW a s sd s2 m1 live (tBuf A.tapes) = (s2.map some, if s2.isSome then 1 else 0) := by
  simp [simW, tBuf, tInp, Fin.ext_iff]

theorem simW_chl : simW a s sd s2 m1 live (tChl A.tapes) = (none, 0) := by
  simp [simW, tChl, tInp, tBuf, tAns, Fin.ext_iff]

theorem simW_ans : simW a s sd s2 m1 live (tAns A.tapes) = (none, if live then m1 else 0) := by
  simp [simW, tAns, tInp, tBuf, Fin.ext_iff]

end EvalW

/-! ### The step -/

theorem tr_sim (full : Bool) (q : Fin A.states) (sd : Bool) (μ : Bool × Bool) (ob : Option Bool)
    (xN : Option Bool) (w : Fin (nT A.tapes) → Option Bool) (e : Empty → Option Bool) (b : Bool) :
    (simN A ℓ Tc full).tr (sSim q sd μ ob) xN w e b = simTr q sd μ (ob.getD b) w := rfl

theorem reads_emb (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (L : List Bool)
    (Fc Fa : ℤ → Option Bool) (pc pa : ℤ) (sd : Bool) (live : Bool)
    (hmir : MirOK A x L cA.tapes.inputPos sd) (hans : AnsOK cA live Fa pa) :
    embF cA L Fc Fa (tInp A.tapes) (embP cA pc pa (tInp A.tapes)) = cA.tapes.inputSymbol ∧
      (fun i : Fin A.tapes => embF cA L Fc Fa ⟨i.val, by have := i.isLt; simp only [nT]; omega⟩
        (embP cA pc pa ⟨i.val, by have := i.isLt; simp only [nT]; omega⟩)) =
        cA.tapes.workTapeSymbols ∧
      (fun o : Fin 3 => if o = 1 ∧ live = true then
        embF cA L Fc Fa (tAns A.tapes) (embP cA pc pa (tAns A.tapes)) else none) =
        cA.answerSymbols := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [embF_inp, embP_inp]; exact inputSymbol_eq cA L sd hmir
  · funext i
    rw [embF_wk _ _ _ _ _ (by simp), embP_wk _ _ _ _ (by simp)]
    rfl
  · simp only [embF_ans, embP_ans]; exact answerSymbols_eq cA live Fa pa hans

theorem upd_apply (t : ℤ → Option Bool) (p : ℤ) (o : Option (Option Bool)) :
    Compose.upd t p o = match o with
      | none => t
      | some s => Function.update t p s := by
  cases o <;> rfl

/-- **An ordinary step of `A` is one step of the simulator.** -/
theorem sim_step (full : Bool) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (q : Fin A.states) (hq : cA.tapes.state = some q) (L : List Bool) (sd : Bool)
    (μ : Bool × Bool) (ob : Option Bool) (ipN : Fin (y.length + 2)) (Fc : ℤ → Option Bool)
    (pc : ℤ) (Fa : ℤ → Option Bool) (pa : ℤ) (hmir : MirOK A x L cA.tapes.inputPos sd)
    (hans : AnsOK cA (μ.1 && μ.2) Fa pa) (b' : Bool) (a : Turing.Action A.tapes Bool (Fin A.states))
    (sy : Fin 3 → Option Bool) (mv : Fin 3 → SignType)
    (htr : A.machine.tr q cA.tapes.inputSymbol cA.tapes.workTapeSymbols cA.answerSymbols
      (ob.getD b') = .step a sy mv) :
    stepB (simN A ℓ Tc full) b' (emb cA (some (sSim q sd μ ob)) ipN L Fc pc Fa pa) =
      emb (cA.step a sy mv) (a.state.map fun q' => sSim q' (newSd a.inputTape sd) μ none) ipN L
        Fc pc Fa (pa + if μ.1 && μ.2 then (mv 1 : ℤ) else 0) := by
  obtain ⟨h1, h2, h3⟩ := reads_emb cA L Fc Fa pc pa sd (μ.1 && μ.2) hmir hans
  unfold emb
  rw [stepB_ncfg (simN A ℓ Tc full) b' (sSim q sd μ ob) ipN _ _ [] 0
    (simW a cA.tapes.inputSymbol sd (sy 2) (mv 1) (μ.1 && μ.2)) none
    (a.state.map fun q' => sSim q' (newSd a.inputTape sd) μ none)]
  swap
  · rw [tr_sim]
    unfold simTr
    simp only
    rw [h1, h2, h3, htr]
    rfl
  have hst : (cA.step a sy mv).tapes = a.apply cA.tapes := rfl
  have hch : ∀ o, (cA.step a sy mv).channels o = ⟨(cA.channels o).queryBuffer ++ (sy o).toList,
      (cA.channels o).answer, (cA.channels o).answerPos + mv o⟩ := fun o => rfl
  simp only [moveInputPos_zero, List.nil_append, Option.toList_none]
  congr 1
  · funext i
    rcases fin_cases7 i with hi | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [simW_wk _ _ _ _ _ _ _ hi, embF_wk _ _ _ _ _ hi, embF_wk _ _ _ _ _ hi,
        embP_wk _ _ _ _ hi, hst, upd_apply]
      simp only [Turing.Action.apply]
      rcases (a.workTapes ⟨↑i, hi⟩).1 with _ | s
      · rfl
      · congr 1
    · rw [simW_trk, embF_trk, embF_trk]; rfl
    · rw [simW_inp, embF_inp, embF_inp]; rfl
    · rw [simW_flg, embF_flg, embF_flg]; rfl
    · rw [simW_buf, embF_buf, embF_buf, embP_buf, hch]
      rcases sy 2 with _ | v
      · simp [Compose.upd]
      · simp [Compose.upd, tapeOfList_append_single]
    · rw [simW_chl, embF_chl, embF_chl]; rfl
    · rw [simW_ans, embF_ans, embF_ans]; rfl
  · funext i
    rcases fin_cases7 i with hi | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [simW_wk _ _ _ _ _ _ _ hi, embP_wk _ _ _ _ hi, embP_wk _ _ _ _ hi, hst]
      simp only [Turing.Action.apply]
    · rw [simW_trk, embP_trk, embP_trk]; simp
    · rw [simW_inp, embP_inp, embP_inp, hst]
      simp only [Turing.Action.apply]
      rw [← inputSymbol_eq cA L sd hmir]
      exact inp_move x L _ sd hmir a.inputTape
    · rw [simW_flg, embP_flg, embP_flg]; simp
    · rw [simW_buf, embP_buf, embP_buf, hch]
      rcases sy 2 with _ | v <;> simp
    · rw [simW_chl, embP_chl, embP_chl]; simp
    · rw [simW_ans, embP_ans, embP_ans]
      split_ifs <;> simp

/-- **A query step of `A` is one step of the simulator** to the state `qNext`. -/
theorem sim_query (full : Bool) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (q : Fin A.states) (L : List Bool) (sd : Bool)
    (μ : Bool × Bool) (ob : Option Bool) (ipN : Fin (y.length + 2)) (Fc : ℤ → Option Bool)
    (pc : ℤ) (Fa : ℤ → Option Bool) (pa : ℤ) (hmir : MirOK A x L cA.tapes.inputPos sd)
    (hans : AnsOK cA (μ.1 && μ.2) Fa pa) (b' : Bool) (o : Fin 3) (nx : Fin A.states)
    (htr : A.machine.tr q cA.tapes.inputSymbol cA.tapes.workTapeSymbols cA.answerSymbols
      (ob.getD b') = .query o nx) :
    stepB (simN A ℓ Tc full) b' (emb cA (some (sSim q sd μ ob)) ipN L Fc pc Fa pa) =
      emb cA (some (qNext o nx sd μ)) ipN L Fc pc Fa pa := by
  obtain ⟨h1, h2, h3⟩ := reads_emb cA L Fc Fa pc pa sd (μ.1 && μ.2) hmir hans
  unfold emb
  rw [stepB_ncfg (simN A ℓ Tc full) b' (sSim q sd μ ob) ipN _ _ [] 0 noW none
    (some (qNext o nx sd μ))]
  · simp only [moveInputPos_zero, List.nil_append, Option.toList_none, noW, Compose.upd,
      add_zero, SignType.coe_zero]
  · rw [tr_sim]
    unfold simTr
    simp only
    rw [h1, h2, h3, htr]
    rfl

end SimN
end SchnorrID
end Foundations
