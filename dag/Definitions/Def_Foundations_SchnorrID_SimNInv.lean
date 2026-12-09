import Definitions.Def_Foundations_SchnorrID_SimNStep
import Definitions.Def_Foundations_SchnorrID_SimNDraw

/-!
# Schnorr identification: invariants of the simulation

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
How the embedding `emb` of `Def_Foundations_SchnorrID_SimNSim` behaves under the steps of `A`:

* `stepO_inl`, `stepO_inr`: the two kinds of steps of `A`, by its instruction;
* `mirOK_step`: the mirror invariant survives a move of the input head (with `newSd`);
* `embF_receive`, `embP_receive` (a query on channel `0` or `1` changes nothing that is embedded),
  `embF_receive2`, `embP_receive2` (a query on channel `2` empties the buffer);
* `embF_upd`, `embP_upd` (the challenge and answer tapes), `emb_init` (`A`'s initial
  configuration is the configuration after the preparation).
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {x y : List Bool}

theorem stepO_inl (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (q : Fin A.states) (b : Bool)
    (c' : Config A.tapes Bool (Fin A.states) (Fin 3) x) (h : stepO A.machine cA q b = .inl c') :
    ∃ a sy mv, A.machine.tr q cA.tapes.inputSymbol cA.tapes.workTapeSymbols cA.answerSymbols b =
      .step a sy mv ∧ c' = cA.step a sy mv := by
  unfold stepO at h
  rcases ht : A.machine.tr q cA.tapes.inputSymbol cA.tapes.workTapeSymbols cA.answerSymbols b with
    ⟨a, sy, mv⟩ | ⟨o, nx⟩
  · rw [ht] at h
    exact ⟨a, sy, mv, rfl, (Sum.inl.inj h).symm⟩
  · rw [ht] at h; cases h

theorem stepO_inr (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (q : Fin A.states) (b : Bool)
    (o : Fin 3) (w : List Bool) (g : List Bool → Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (h : stepO A.machine cA q b = .inr ((o, w), g)) :
    ∃ nx, A.machine.tr q cA.tapes.inputSymbol cA.tapes.workTapeSymbols cA.answerSymbols b =
      .query o nx ∧ w = (cA.channels o).queryBuffer ∧ g = fun r => cA.receive o nx r := by
  unfold stepO at h
  rcases ht : A.machine.tr q cA.tapes.inputSymbol cA.tapes.workTapeSymbols cA.answerSymbols b with
    ⟨a, sy, mv⟩ | ⟨o', nx⟩
  · rw [ht] at h; cases h
  · rw [ht] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨nx, rfl, rfl, rfl⟩

/-! ### The mirror invariant -/

theorem mirOK_step (L : List Bool) (ip : Fin (x.length + 2)) (sd : Bool) (f : ℕ)
    (h : MirOK A x L ip sd) (hf : ip.val + (f + 1) ≤ A.time + 1) (m : SignType) :
    MirOK A x L (moveInputPos ip m) (newSd m sd) ∧ (moveInputPos ip m).val + f ≤ A.time + 1 := by
  have hv := val_moveInputPos_eq ip m
  have hle := val_moveInputPos_le ip m
  obtain ⟨hL, h0, h1⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
  · rcases hL with hL | ⟨hL, hip, hx⟩
    · exact Or.inl hL
    · exact Or.inr ⟨hL, by omega, hx⟩
  · intro hz
    rcases m with _ | _ | _
    · simp only [newSd, show (SignType.zero = 1) = False by decide,
        show (SignType.zero = -1) = False by decide, if_false]
      have he : moveInputPos ip SignType.zero = ip := moveInputPos_zero ip
      rw [he] at hz; exact h0 hz
    · simp [newSd, show (SignType.neg = 1) = False by decide]
    · exfalso
      have : (SignType.pos : ℤ) = 1 := rfl
      omega
  · intro hz
    rcases m with _ | _ | _
    · simp only [newSd, show (SignType.zero = 1) = False by decide,
        show (SignType.zero = -1) = False by decide, if_false]
      have he : moveInputPos ip SignType.zero = ip := moveInputPos_zero ip
      rw [he] at hz; exact h1 hz
    · exfalso
      have : (SignType.neg : ℤ) = -1 := rfl
      have := ip.isLt
      omega
    · simp [newSd]

/-! ### Queries -/

theorem receive_tapes (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) :
    (cA.receive o nx r).tapes = { cA.tapes with state := some nx } := rfl

theorem embF_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) (ho : o ≠ 2) (L : List Bool) (Fc Fa : ℤ → Option Bool) :
    embF (cA.receive o nx r) L Fc Fa = embF cA L Fc Fa := by
  have hc : (cA.receive o nx r).channels 2 = cA.channels 2 := by
    simp [Config.receive, Function.update_of_ne (Ne.symm ho)]
  unfold embF; rw [hc]; rfl

theorem embP_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) (ho : o ≠ 2) (pc pa : ℤ) :
    embP (cA.receive o nx r) pc pa = embP cA pc pa := by
  have hc : (cA.receive o nx r).channels 2 = cA.channels 2 := by
    simp [Config.receive, Function.update_of_ne (Ne.symm ho)]
  unfold embP; rw [hc]; rfl

theorem embF_receive2 (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (nx : Fin A.states)
    (r : List Bool) (L : List Bool) (Fc Fa : ℤ → Option Bool) :
    embF (cA.receive 2 nx r) L Fc Fa =
      Function.update (embF cA L Fc Fa) (tBuf A.tapes) fun _ => none := by
  funext i
  by_cases hi : i = tBuf A.tapes
  · subst hi; rw [Function.update_self, embF_buf]; simp [Config.receive]
  · rw [Function.update_of_ne hi]
    rcases fin_cases7 i with h | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [embF_wk _ _ _ _ _ h, embF_wk _ _ _ _ _ h]; rfl
    · rw [embF_trk, embF_trk]
    · rw [embF_inp, embF_inp]
    · rw [embF_flg, embF_flg]
    · exact absurd rfl hi
    · rw [embF_chl, embF_chl]
    · rw [embF_ans, embF_ans]

theorem embP_receive2 (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (nx : Fin A.states)
    (r : List Bool) (pc pa : ℤ) :
    embP (cA.receive 2 nx r) pc pa = Function.update (embP cA pc pa) (tBuf A.tapes) 0 := by
  funext i
  by_cases hi : i = tBuf A.tapes
  · subst hi; rw [Function.update_self, embP_buf]; simp [Config.receive]
  · rw [Function.update_of_ne hi]
    rcases fin_cases7 i with h | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [embP_wk _ _ _ _ h, embP_wk _ _ _ _ h]; rfl
    · rw [embP_trk, embP_trk]
    · rw [embP_inp, embP_inp]; rfl
    · rw [embP_flg, embP_flg]
    · exact absurd rfl hi
    · rw [embP_chl, embP_chl]
    · rw [embP_ans, embP_ans]

/-! ### The challenge and answer tapes -/

theorem embF_upd (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (L : List Bool)
    (Fc Fa X Y : ℤ → Option Bool) :
    Function.update (Function.update (embF cA L Fc Fa) (tChl A.tapes) X) (tAns A.tapes) Y =
      embF cA L X Y := by
  funext i
  by_cases ha : i = tAns A.tapes
  · subst ha; rw [Function.update_self, embF_ans]
  · rw [Function.update_of_ne ha]
    by_cases hc : i = tChl A.tapes
    · subst hc; rw [Function.update_self, embF_chl]
    · rw [Function.update_of_ne hc]
      rcases fin_cases7 i with h | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [embF_wk _ _ _ _ _ h, embF_wk _ _ _ _ _ h]
      · rw [embF_trk, embF_trk]
      · rw [embF_inp, embF_inp]
      · rw [embF_flg, embF_flg]
      · rw [embF_buf, embF_buf]
      · exact absurd rfl hc
      · exact absurd rfl ha

theorem embP_upd (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (pc pa X Y : ℤ) :
    Function.update (Function.update (embP cA pc pa) (tChl A.tapes) X) (tAns A.tapes) Y =
      embP cA X Y := by
  funext i
  by_cases ha : i = tAns A.tapes
  · subst ha; rw [Function.update_self, embP_ans]
  · rw [Function.update_of_ne ha]
    by_cases hc : i = tChl A.tapes
    · subst hc; rw [Function.update_self, embP_chl]
    · rw [Function.update_of_ne hc]
      rcases fin_cases7 i with h | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [embP_wk _ _ _ _ h, embP_wk _ _ _ _ h]
      · rw [embP_trk, embP_trk]
      · rw [embP_inp, embP_inp]
      · rw [embP_flg, embP_flg]
      · rw [embP_buf, embP_buf]
      · exact absurd rfl hc
      · exact absurd rfl ha

/-! ### The start -/

theorem emb_init (full : Bool) :
    embF (A.machine.initialConfig x) (mirL y Tc full) (fun _ => none) (fun _ => none) =
      initF A.tapes y Tc full ∧
    embP (A.machine.initialConfig x) 0 0 = initP A.tapes := by
  have hne1 : tTrk A.tapes ≠ tInp A.tapes := by simp [tTrk, tInp, Fin.ext_iff]
  have hne2 : tTrk A.tapes ≠ tFlg A.tapes := by simp [tTrk, tFlg, Fin.ext_iff]
  have hne3 : tFlg A.tapes ≠ tInp A.tapes := by simp [tFlg, tInp, Fin.ext_iff]
  have hne4 : tBuf A.tapes ≠ tInp A.tapes := by simp [tBuf, tInp, Fin.ext_iff]
  have hne5 : tBuf A.tapes ≠ tFlg A.tapes := by simp [tBuf, tFlg, Fin.ext_iff]
  have hne6 : tChl A.tapes ≠ tInp A.tapes := by simp [tChl, tInp, Fin.ext_iff]
  have hne7 : tChl A.tapes ≠ tFlg A.tapes := by simp [tChl, tFlg, Fin.ext_iff]
  have hne8 : tAns A.tapes ≠ tInp A.tapes := by simp [tAns, tInp, Fin.ext_iff]
  have hne9 : tAns A.tapes ≠ tFlg A.tapes := by simp [tAns, tFlg, Fin.ext_iff]
  constructor
  · funext i
    rcases fin_cases7 i with h | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [embF_wk _ _ _ _ _ h]
      have h1 : i ≠ tInp A.tapes := by intro he; subst he; simp [tInp] at h
      have h2 : i ≠ tFlg A.tapes := by intro he; subst he; simp [tFlg] at h
      simp only [initF, h1, h2, if_false]; rfl
    · rw [embF_trk]; simp [initF, hne1, hne2]
    · rw [embF_inp]; simp [initF]
    · rw [embF_flg]; simp [initF, hne3]
    · rw [embF_buf]; simp [initF, hne4, hne5, MultiTapeMachine.initialConfig]
    · rw [embF_chl]; simp [initF, hne6, hne7]
    · rw [embF_ans]; simp [initF, hne8, hne9]
  · funext i
    rcases fin_cases7 i with h | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [embP_wk _ _ _ _ h]; rfl
    · rw [embP_trk]; rfl
    · rw [embP_inp]; simp [initP, MultiTapeMachine.initialConfig]
    · rw [embP_flg]; rfl
    · rw [embP_buf]; simp [initP, MultiTapeMachine.initialConfig]
    · rw [embP_chl]; rfl
    · rw [embP_ans]; rfl

end SimN
end SchnorrID
end Foundations
