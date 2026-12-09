import Definitions.Def_Foundations_TapeRelay_Fin

/-!
# The tape relay: simulation, law and cost

The law and the cost of the tape relay machine of `Def_Foundations_TapeRelay`.

* **Simulation** (`law_sim`): during the simulation the relay machine's configuration is `embS`:
  `A`'s work tapes, the routed output `route o 1`, `route o 2`, `route o 3` and the history
  `hdW h b`, `hmW h b` (heads at the ends), the clock with `n` cells left. A simulated ordinary
  step is one step (`embS_step`), a query is the query and the tick that writes the separator
  (`embS_tick`), so the history oracle's record `h ++ [(0, b)]` is what the tapes hold.
* **`law_trelay`**, **`runWith_trelay`**: for a bounded router (`Router.Bounded`), the output and
  the final oracle state of `trelay R A w₀` against any oracle `O` are those of `A` run on `w₀`
  against the history oracle `Relay.histO O`, followed by `finLaw` of its output and history:
  ```
  (trelay R A w₀).runWith O x s =
    (runWith (histO O) (A.machine.runOracleConfigFrom A.time (A.machine.initialConfig w₀)) (s, [])).bind
      fun r => finLaw O (R.acc (R.ouRun o)) (R.xw o) (R.vw o) (r.2.2.map Prod.snd)
        (r.1.channels 0).queryBuffer r.2.1          -- o = r.1.tapes.output
  ```
  `runWith_trelay_of_flush`: the same with `A.runWith` when the finisher's law does not depend on
  the leftover buffer (e.g. `finLaw_unit` for oracles with state `Unit`).
* **Cost** (`cost_trelay_le`): `(trelay R A w₀).cost ≤ tFactor R |w₀| · A.cost` with
  `tFactor R wl = 6 xB + 3 vB + 45 + kDesc R wl`, `kDesc R wl = 42515280 K (22 + size K)`,
  `K = 2 (wl + 2) |Ou| + 26`: polynomial in `|w₀|`, the number of router states and the bounds
  `xB`, `vB` (`time_trelay_le`: `time ≤ (xB + 15) T + 5 xB + 3 vB + 30`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.TRelay

open SigabaNeo Cslib Turing MultiTapeMachine Foundations.Relay

/-! ### Writing an optional bit -/

theorem wr_tape (w : List Bool) (ob : Option Bool) :
    (match (wr ob).1 with
      | none => tapeOfList w
      | some c => Function.update (tapeOfList w) (w.length : ℤ) c) = tapeOfList (w ++ ob.toList) := by
  rcases ob with _ | b
  · simp [wr]
  · simp [wr, tapeOfList_append_single]

theorem wr_pos (w : List Bool) (ob : Option Bool) :
    (w.length : ℤ) + ((wr ob).2 : ℤ) = ((w ++ ob.toList).length : ℤ) := by
  rcases ob with _ | b <;> simp [wr]

/-! ### The simulation -/

section Sim

variable {R : Router} {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  {M : MultiTapePTM kA Bool SA (Fin 1)} {T : ℕ} {w₀ : List Bool}
  {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

variable (R) (T) in
/-- The tapes during the simulation of `c` with the history `h`. -/
def simF (c : Config kA Bool SA (Fin 1) w₀) (h : List (Fin 1 × List Bool)) (j : Fin (kA + 5 + 3)) :
    ℤ → Option Bool :=
  if hj : j.val < kA then c.tapes.workTapes ⟨j.val, hj⟩
  else if j.val = kA then tapeOfList (R.route c.tapes.output 1)
  else if j.val = kA + 1 then tapeOfList (R.route c.tapes.output 2)
  else if j.val = kA + 2 then tapeOfList (R.route c.tapes.output 3)
  else if j.val = kA + 3 then tapeOfList (hdW (h.map Prod.snd) (c.channels 0).queryBuffer)
  else if j.val = kA + 4 then tapeOfList (hmW (h.map Prod.snd) (c.channels 0).queryBuffer)
  else if j.val = kA + 6 then Compose.clkW (T + 1)
  else if j.val = kA + 5 then fun _ => none
  else Compose.flagTape

variable (R) in
/-- The heads during the simulation, the clock with `n` cells left. -/
def simP (c : Config kA Bool SA (Fin 1) w₀) (h : List (Fin 1 × List Bool)) (n : ℕ)
    (j : Fin (kA + 5 + 3)) : ℤ :=
  if hj : j.val < kA then c.tapes.workTapePos ⟨j.val, hj⟩
  else if j.val = kA then ((R.route c.tapes.output 1).length : ℤ)
  else if j.val = kA + 1 then ((R.route c.tapes.output 2).length : ℤ)
  else if j.val = kA + 2 then ((R.route c.tapes.output 3).length : ℤ)
  else if j.val = kA + 3 ∨ j.val = kA + 4 then
    ((hdW (h.map Prod.snd) (c.channels 0).queryBuffer).length : ℤ)
  else if j.val = kA + 6 then 1 - (n : ℤ) else 0

/-- The relay machine simulating `c` with the history `h`, `n` clock cells left, in state `st`. -/
def embS (st : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀) (h : List (Fin 1 × List Bool))
    (n : ℕ) : Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x :=
  ⟨⟨some st, ip1 x, simF R T c h, simP R c h n, []⟩, c.channels⟩

/-- The state simulating `c` (the finisher once `c` has halted). -/
def stOf (c : Config kA Bool SA (Fin 1) w₀) : BS R kA SA T w₀ :=
  match c.tapes.state with
  | some q => sSim w₀ q c.tapes.inputPos (R.ouRun c.tapes.output)
  | none => finOf w₀ (R.ouRun c.tapes.output)

theorem embS_eq_fc (st : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀)
    (h : List (Fin 1 × List Bool)) (n : ℕ) :
    embS (x := x) st c h n = fc st (ip1 x) (simF R T c h) (simP R c h n) (c.channels 0) [] := by
  refine Config.ext rfl ?_
  funext o
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho; rfl

theorem symbols_wt (st : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀)
    (h : List (Fin 1 × List Bool)) (n : ℕ) (i : Fin kA) :
    (embS (x := x) st c h n).tapes.workTapeSymbols (wt i) = c.tapes.workTapeSymbols i := by
  simp [embS, Cfg.workTapeSymbols, simF, simP, wt]

theorem symbols_ck (st : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀)
    (h : List (Fin 1 × List Bool)) (n : ℕ) :
    (embS (x := x) st c h n).tapes.workTapeSymbols (tCk kA) =
      Compose.clkW (T + 1) (1 - (n : ℤ)) := by
  simp [embS, Cfg.workTapeSymbols, simF, simP, tCk]

theorem vsym_eq (c : Config kA Bool SA (Fin 1) w₀) : vsym w₀ c.tapes.inputPos = c.tapes.inputSymbol :=
  Inline.inputSymbol_congr rfl

/-- The tape indices. -/
theorem idx (j : Fin (kA + 5 + 3)) : (∃ i : Fin kA, j = wt i) ∨ j = tXp kA ∨ j = tXm kA ∨
    j = tVt kA ∨ j = tHd kA ∨ j = tHm kA ∨ j = ⟨kA + 5, by omega⟩ ∨ j = tCk kA ∨
    j = ⟨kA + 7, by omega⟩ := by
  rcases j with ⟨v, hv⟩
  by_cases h : v < kA
  · exact Or.inl ⟨⟨v, h⟩, rfl⟩
  · have : v = kA ∨ v = kA + 1 ∨ v = kA + 2 ∨ v = kA + 3 ∨ v = kA + 4 ∨ v = kA + 5 ∨
        v = kA + 6 ∨ v = kA + 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> subst e <;> simp [tXp, tXm, tVt, tHd, tHm, tCk]

section Idx

variable (c : Config kA Bool SA (Fin 1) w₀) (h : List (Fin 1 × List Bool)) (n : ℕ)

theorem simF_wt (i : Fin kA) : simF R T c h (wt i) = c.tapes.workTapes i := by simp [simF, wt]
theorem simF_Xp : simF R T c h (tXp kA) = tapeOfList (R.route c.tapes.output 1) := by
  simp [simF, tXp]
theorem simF_Xm : simF R T c h (tXm kA) = tapeOfList (R.route c.tapes.output 2) := by
  simp [simF, tXm]
theorem simF_Vt : simF R T c h (tVt kA) = tapeOfList (R.route c.tapes.output 3) := by
  simp [simF, tVt]
theorem simF_Hd : simF R T c h (tHd kA) =
    tapeOfList (hdW (h.map Prod.snd) (c.channels 0).queryBuffer) := by simp [simF, tHd]
theorem simF_Hm : simF R T c h (tHm kA) =
    tapeOfList (hmW (h.map Prod.snd) (c.channels 0).queryBuffer) := by simp [simF, tHm]
theorem simF_Tr : simF R T c h ⟨kA + 5, by omega⟩ = fun _ => none := by simp [simF]
theorem simF_Ck : simF R T c h (tCk kA) = Compose.clkW (T + 1) := by simp [simF, tCk]
theorem simF_Fl : simF R T c h ⟨kA + 7, by omega⟩ = Compose.flagTape := by simp [simF]

theorem simP_wt (i : Fin kA) : simP R c h n (wt i) = c.tapes.workTapePos i := by simp [simP, wt]
theorem simP_Xp : simP R c h n (tXp kA) = ((R.route c.tapes.output 1).length : ℤ) := by
  simp [simP, tXp]
theorem simP_Xm : simP R c h n (tXm kA) = ((R.route c.tapes.output 2).length : ℤ) := by
  simp [simP, tXm]
theorem simP_Vt : simP R c h n (tVt kA) = ((R.route c.tapes.output 3).length : ℤ) := by
  simp [simP, tVt]
theorem simP_Hd : simP R c h n (tHd kA) =
    ((hdW (h.map Prod.snd) (c.channels 0).queryBuffer).length : ℤ) := by simp [simP, tHd]
theorem simP_Hm : simP R c h n (tHm kA) =
    ((hdW (h.map Prod.snd) (c.channels 0).queryBuffer).length : ℤ) := by simp [simP, tHm]
theorem simP_Tr : simP R c h n ⟨kA + 5, by omega⟩ = 0 := by simp [simP]
theorem simP_Ck : simP R c h n (tCk kA) = 1 - (n : ℤ) := by simp [simP, tCk]
theorem simP_Fl : simP R c h n ⟨kA + 7, by omega⟩ = 0 := by simp [simP]

end Idx

section IdxW

variable {S : Type} (a : Turing.Action kA Bool S) (u : R.Ou) (sy : Option Bool)

theorem simW_wt (i : Fin kA) : simW R a u sy (wt i) = a.workTapes i := by simp [simW, wt]
theorem simW_Xp : simW R a u sy (tXp kA) = wr (R.routeOut u a.output 1) := by simp [simW, tXp]
theorem simW_Xm : simW R a u sy (tXm kA) = wr (R.routeOut u a.output 2) := by simp [simW, tXm]
theorem simW_Vt : simW R a u sy (tVt kA) = wr (R.routeOut u a.output 3) := by simp [simW, tVt]
theorem simW_Hd : simW R a u sy (tHd kA) = wr sy := by simp [simW, tHd]
theorem simW_Hm : simW R a u sy (tHm kA) = wr (sy.map fun _ => true) := by simp [simW, tHm]
theorem simW_Tr : simW R a u sy ⟨kA + 5, by omega⟩ = (none, 0) := by simp [simW]
theorem simW_Ck : simW R a u sy (tCk kA) = (none, 1) := by simp [simW, tCk]
theorem simW_Fl : simW R a u sy ⟨kA + 7, by omega⟩ = (none, 0) := by simp [simW]

end IdxW

theorem tickW_Hd : tickW kA (tHd kA) = (some (some false), 1) := by simp [tickW, tHd]
theorem tickW_Hm : tickW kA (tHm kA) = (some (some false), 1) := by simp [tickW, tHm]
theorem tickW_Ck : tickW kA (tCk kA) = (none, 1) := by simp [tickW, tCk]
theorem tickW_other (j : Fin (kA + 5 + 3)) (h1 : j ≠ tHd kA) (h2 : j ≠ tHm kA)
    (h3 : j ≠ tCk kA) : tickW kA j = (none, 0) := by
  have a1 : j.val ≠ kA + 3 := fun e => h1 (Fin.ext e)
  have a2 : j.val ≠ kA + 4 := fun e => h2 (Fin.ext e)
  have a3 : j.val ≠ kA + 6 := fun e => h3 (Fin.ext e)
  simp [tickW, a1, a2, a3]

theorem hdW_app (hh : List (List Bool)) (b : List Bool) (ob : Option Bool) :
    hdW hh b ++ ob.toList = hdW hh (b ++ ob.toList) := by simp [hdW]

theorem hmW_app (hh : List (List Bool)) (b : List Bool) (ob : Option Bool) :
    hmW hh b ++ (ob.map fun _ => true).toList = hmW hh (b ++ ob.toList) := by
  rcases ob with _ | c <;> simp [hmW, List.replicate_succ']

/-- **A simulated ordinary step.** -/
theorem embS_step (st st' : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀)
    (h : List (Fin 1 × List Bool)) (n : ℕ) (a : Turing.Action kA Bool SA)
    (sy : Fin 1 → Option Bool) (mv : Fin 1 → SignType) :
    (embS (x := x) st c h (n + 1)).step
        (mkA (simW R a (R.ouRun c.tapes.output) (sy 0)) none (some st')) sy mv =
      embS st' (c.step a sy mv) h n := by
  have hout : (c.step a sy mv).tapes.output = c.tapes.output ++ a.output.toList := rfl
  have hbuf : ((c.step a sy mv).channels 0).queryBuffer =
      (c.channels 0).queryBuffer ++ (sy 0).toList := rfl
  have hlm : (hmW (h.map Prod.snd) (c.channels 0).queryBuffer).length =
      (hdW (h.map Prod.snd) (c.channels 0).queryBuffer).length := length_hmW _ _
  have hlm2 : (hmW (h.map Prod.snd) ((c.channels 0).queryBuffer ++ (sy 0).toList)).length =
      (hdW (h.map Prod.snd) ((c.channels 0).queryBuffer ++ (sy 0).toList)).length := length_hmW _ _
  refine Config.ext ?_ rfl
  refine Cfg.ext rfl (by simp [embS, Config.step, Turing.Action.apply, mkA]) ?_ ?_
    (by simp [embS, Config.step, Turing.Action.apply, mkA])
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA]
    rcases idx j with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [simW_wt, simF_wt, simP_wt]
    · rw [simW_Xp, simF_Xp, simP_Xp, simF_Xp]; dsimp only; rw [R.route_snoc]
      cases R.routeOut (R.ouRun c.tapes.output) a.output 1 <;> simp [wr, tapeOfList_append_single]
    · rw [simW_Xm, simF_Xm, simP_Xm, simF_Xm]; dsimp only; rw [R.route_snoc]
      cases R.routeOut (R.ouRun c.tapes.output) a.output 2 <;> simp [wr, tapeOfList_append_single]
    · rw [simW_Vt, simF_Vt, simP_Vt, simF_Vt]; dsimp only; rw [R.route_snoc]
      cases R.routeOut (R.ouRun c.tapes.output) a.output 3 <;> simp [wr, tapeOfList_append_single]
    · rw [simW_Hd, simF_Hd, simP_Hd, simF_Hd]; dsimp only; rw [← hdW_app]
      cases sy 0 <;> simp [wr, tapeOfList_append_single]
    · rw [simW_Hm, simF_Hm, simP_Hm, simF_Hm]; dsimp only; rw [← hmW_app, ← hlm]
      cases sy 0 <;> simp [wr, tapeOfList_append_single]
    · rw [simW_Tr, simF_Tr, simF_Tr]
    · rw [simW_Ck, simF_Ck, simF_Ck]
    · rw [simW_Fl, simF_Fl, simF_Fl]
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA]
    rcases idx j with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [simW_wt, simP_wt]
    · rw [simW_Xp, simP_Xp, simP_Xp]; dsimp only; rw [R.route_snoc]
      cases R.routeOut (R.ouRun c.tapes.output) a.output 1 <;> simp [wr]
    · rw [simW_Xm, simP_Xm, simP_Xm]; dsimp only; rw [R.route_snoc]
      cases R.routeOut (R.ouRun c.tapes.output) a.output 2 <;> simp [wr]
    · rw [simW_Vt, simP_Vt, simP_Vt]; dsimp only; rw [R.route_snoc]
      cases R.routeOut (R.ouRun c.tapes.output) a.output 3 <;> simp [wr]
    · rw [simW_Hd, simP_Hd, simP_Hd]; dsimp only; rw [← hdW_app]
      cases sy 0 <;> simp [wr]
    · rw [simW_Hm, simP_Hm, simP_Hm]; dsimp only; rw [← hdW_app]
      cases sy 0 <;> simp [wr]
    · rw [simW_Tr, simP_Tr, simP_Tr]; simp
    · rw [simW_Ck, simP_Ck, simP_Ck]; simp; ring
    · rw [simW_Fl, simP_Fl, simP_Fl]; simp

/-- **The tick after a query** writes the separator: the history gains the submitted buffer. -/
theorem embS_tick (st st' : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀)
    (h : List (Fin 1 × List Bool)) (n : ℕ) (q' : SA) (r : List Bool) :
    (⟨⟨some st, ip1 x, simF R T c h, simP R c h (n + 1), []⟩, (c.receive 0 q' r).channels⟩ :
        Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x).step
        (mkA (tickW kA) none (some st')) noSy noMv =
      embS st' (c.receive 0 q' r) (h ++ [(0, (c.channels 0).queryBuffer)]) n := by
  have hbuf : ((c.receive 0 q' r).channels 0).queryBuffer = [] := by simp [Config.receive]
  have hout : (c.receive 0 q' r).tapes.output = c.tapes.output := rfl
  have hwt : (c.receive 0 q' r).tapes.workTapes = c.tapes.workTapes := rfl
  have hwp : (c.receive 0 q' r).tapes.workTapePos = c.tapes.workTapePos := rfl
  have hD : hdW ((h ++ [(0, (c.channels 0).queryBuffer)]).map Prod.snd) [] =
      hdW (h.map Prod.snd) (c.channels 0).queryBuffer ++ [false] := by
    rw [List.map_append]; exact hdW_sep _ _
  have hM : hmW ((h ++ [(0, (c.channels 0).queryBuffer)]).map Prod.snd) [] =
      hmW (h.map Prod.snd) (c.channels 0).queryBuffer ++ [false] := by
    rw [List.map_append]; exact hmW_sep _ _
  have hl := length_hmW (h.map Prod.snd) (c.channels 0).queryBuffer
  have hne : ∀ j : Fin (kA + 5 + 3), (∃ i : Fin kA, j = wt i) ∨ j = tXp kA ∨ j = tXm kA ∨
      j = tVt kA ∨ j = ⟨kA + 5, by omega⟩ ∨ j = ⟨kA + 7, by omega⟩ →
      j ≠ tHd kA ∧ j ≠ tHm kA ∧ j ≠ tCk kA := by
    intro j hj
    rcases hj with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
      simp [wt, tXp, tXm, tVt, tHd, tHm, tCk, Fin.ext_iff] <;> omega
  refine Config.ext ?_ (by funext o; simp [Config.step, noSy, noMv, embS])
  refine Cfg.ext rfl (by simp [embS, Config.step, Turing.Action.apply, mkA]) ?_ ?_
    (by simp [embS, Config.step, Turing.Action.apply, mkA])
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA]
    rcases idx j with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inl ⟨i, rfl⟩)
      rw [tickW_other _ a1 a2 a3, simF_wt, simF_wt, hwt]
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inl rfl))
      rw [tickW_other _ a1 a2 a3, simF_Xp, simF_Xp, hout]
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inl rfl)))
      rw [tickW_other _ a1 a2 a3, simF_Xm, simF_Xm, hout]
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rw [tickW_other _ a1 a2 a3, simF_Vt, simF_Vt, hout]
    · rw [tickW_Hd, simF_Hd, simP_Hd, simF_Hd, hbuf, hD, tapeOfList_append_single]
    · rw [tickW_Hm, simF_Hm, simP_Hm, simF_Hm, hbuf, hM, tapeOfList_append_single, hl]
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rw [tickW_other _ a1 a2 a3, simF_Tr, simF_Tr]
    · rw [tickW_Ck, simF_Ck, simF_Ck]
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [tickW_other _ a1 a2 a3, simF_Fl, simF_Fl]
  · funext j
    simp only [embS, Config.step, Turing.Action.apply, mkA]
    rcases idx j with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inl ⟨i, rfl⟩)
      rw [tickW_other _ a1 a2 a3, simP_wt, simP_wt, hwp]; simp
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inl rfl))
      rw [tickW_other _ a1 a2 a3, simP_Xp, simP_Xp, hout]; simp
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inl rfl)))
      rw [tickW_other _ a1 a2 a3, simP_Xm, simP_Xm, hout]; simp
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rw [tickW_other _ a1 a2 a3, simP_Vt, simP_Vt, hout]; simp
    · rw [tickW_Hd, simP_Hd, simP_Hd, hbuf, hD]; simp
    · rw [tickW_Hm, simP_Hm, simP_Hm, hbuf, hD]; simp
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rw [tickW_other _ a1 a2 a3, simP_Tr, simP_Tr]; simp
    · rw [tickW_Ck, simP_Ck, simP_Ck]; simp; ring
    · obtain ⟨a1, a2, a3⟩ := hne _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [tickW_other _ a1 a2 a3, simP_Fl, simP_Fl]; simp

theorem stOf_step (c : Config kA Bool SA (Fin 1) w₀) (a : Turing.Action kA Bool SA)
    (sy : Fin 1 → Option Bool) (mv : Fin 1 → SignType) :
    (match a.state with
      | some q' => sSim w₀ q' (moveInputPos c.tapes.inputPos a.inputTape)
          (R.ouNext (R.ouRun c.tapes.output) a.output)
      | none => finOf w₀ (R.ouNext (R.ouRun c.tapes.output) a.output) : BS R kA SA T w₀) =
      stOf (c.step a sy mv) := by
  unfold stOf
  have : (c.step a sy mv).tapes.output = c.tapes.output ++ a.output.toList := rfl
  rw [this, R.ouRun_snoc]
  simp only [Config.step, Turing.Action.apply]

/-- The instruction of the relay machine in a simulation state with a live clock. -/
theorem tr_sim (st : BS R kA SA T w₀) (c : Config kA Bool SA (Fin 1) w₀) (q : SA)
    (h : List (Fin 1 × List Bool)) (n : ℕ) (hn : n + 1 ≤ T) (inp : Option Bool) (bit : Bool) :
    (relayPTM R M T w₀).tr (sSim w₀ q c.tapes.inputPos (R.ouRun c.tapes.output)) inp
        (embS (x := x) st c h (n + 1)).tapes.workTapeSymbols
        (embS (x := x) st c h (n + 1)).answerSymbols bit =
      match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | .step a sy mv => .step (mkA (simW R a (R.ouRun c.tapes.output) (sy 0)) none
          (some (match a.state with
          | some q' => sSim w₀ q' (moveInputPos c.tapes.inputPos a.inputTape)
              (R.ouNext (R.ouRun c.tapes.output) a.output)
          | none => finOf w₀ (R.ouNext (R.ouRun c.tapes.output) a.output)))) sy mv
      | .query o nx => .query o (sTick w₀ nx c.tapes.inputPos (R.ouRun c.tapes.output)) := by
  have hclk : ¬ (embS (x := x) st c h (n + 1)).tapes.workTapeSymbols (tCk kA) ≠ some true := by
    rw [symbols_ck]
    simp only [Compose.clkW, ne_eq, not_not, ite_eq_left_iff, not_and, not_le, reduceCtorEq,
      imp_false, Classical.not_imp, not_lt]
    push_cast
    omega
  have h1 : (fun i => (embS (x := x) st c h (n + 1)).tapes.workTapeSymbols (wt i)) =
      c.tapes.workTapeSymbols := funext (symbols_wt st c h (n + 1))
  change simTr R M T w₀ q c.tapes.inputPos (R.ouRun c.tapes.output) _ _ bit = _
  rw [simTr, if_neg hclk, vsym_eq, h1]
  rfl

/-- The length of the history tape. -/
def hlen (c : Config kA Bool SA (Fin 1) w₀) (h : List (Fin 1 × List Bool)) : ℕ :=
  (hdW (h.map Prod.snd) (c.channels 0).queryBuffer).length

/-- The finisher law of a final configuration and history. -/
noncomputable def finOfCfg (r : Config kA Bool SA (Fin 1) w₀ × σ × List (Fin 1 × List Bool)) :
    PMF (List Bool × σ) :=
  finLaw O (R.acc (R.ouRun r.1.tapes.output)) (R.xw r.1.tapes.output) (R.vw r.1.tapes.output)
    (r.2.2.map Prod.snd) (r.1.channels 0).queryBuffer r.2.1

/-- **A halted simulated machine**: the finisher runs. -/
theorem law_sim_fin (hB : R.Bounded) (c : Config kA Bool SA (Fin 1) w₀)
    (h : List (Fin 1 × List Bool)) (s : σ) (n : ℕ) (hT : hlen c h ≤ T) (N : ℕ)
    (hN : finTime T R.xB R.vB ≤ N) :
    (lawB R M T w₀ O N (embS (x := x) (finOf w₀ (R.ouRun c.tapes.output)) c h n) s).map outSt =
      finOfCfg (R := R) O (c, s, h) := by
  rw [embS_eq_fc]
  unfold finOfCfg
  refine law_fin O (ip1 x) (simF R T c h) (simP R c h n) (c.channels 0) s (R.ouRun c.tapes.output)
    (R.route c.tapes.output 1) (R.route c.tapes.output 2) (R.route c.tapes.output 3)
    (h.map Prod.snd) (c.channels 0).queryBuffer ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl T R.xB R.vB hT
    (fun hacc => hB _ hacc) N hN
  all_goals simp [simF, simP, tXp, tXm, tVt, tHd, tHm, hlen]

/-- **Correctness of the simulation.** -/
theorem law_sim (hB : R.Bounded) :
    ∀ n (c : Config kA Bool SA (Fin 1) w₀) (h : List (Fin 1 × List Bool)) (s : σ), n ≤ T →
      hlen c h + n ≤ T → ∀ N, 2 * n + 1 + finTime T R.xB R.vB ≤ N →
      (lawB R M T w₀ O N (embS (x := x) (stOf c) c h n) s).map outSt =
        (ProbOracleComp.runWith (histO O) (M.runOracleConfigFrom n c) (s, h)).bind
          (finOfCfg (R := R) O) := by
  intro n
  induction n with
  | zero =>
    intro c h s _ hT N hN
    cases hc : c.tapes.state with
    | none =>
      rw [SigabaNeo.law_halted _ _ _ _ _ hc, PMF.pure_bind]
      have hst : stOf (T := T) c = finOf w₀ (R.ouRun c.tapes.output) := by simp [stOf, hc]
      rw [hst]
      exact law_sim_fin O hB c h s 0 (by omega) N (by omega)
    | some q =>
      rw [law_zero, PMF.pure_bind]
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hst : stOf (T := T) c = sSim w₀ q c.tapes.inputPos (R.ouRun c.tapes.output) := by
        simp [stOf, hc]
      rw [hst]
      unfold lawB
      rw [SigabaNeo.law_succ_det _ _ N' _ s rfl
        (action := mkA (noW kA) none (some (finOf w₀ (R.ouRun c.tapes.output)))) (symbol := noSy)
        (move := noMv) (fun bit => by
          change simTr R M T w₀ q c.tapes.inputPos (R.ouRun c.tapes.output) _ _ bit = _
          rw [simTr, if_pos (by rw [symbols_ck]; simp [Compose.clkW])])]
      rw [embS_eq_fc, fc_step_noW, Option.toList_none, List.append_nil, ← embS_eq_fc]
      exact law_sim_fin O hB c h s 0 (by omega) N' (by omega)
  | succ n ih =>
    intro c h s hn hT N hN
    cases hc : c.tapes.state with
    | none =>
      rw [SigabaNeo.law_halted _ _ _ _ _ hc, PMF.pure_bind]
      have hst : stOf (T := T) c = finOf w₀ (R.ouRun c.tapes.output) := by simp [stOf, hc]
      rw [hst]
      exact law_sim_fin O hB c h s (n + 1) (by omega) N (by omega)
    | some q =>
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hst : stOf (T := T) c = sSim w₀ q c.tapes.inputPos (R.ouRun c.tapes.output) := by
        simp [stOf, hc]
      rw [hst]
      unfold lawB
      rw [SigabaNeo.law_succ_live _ _ N' _ s rfl, SigabaNeo.law_succ_live _ _ n _ (s, h) hc,
        PMF.map_bind, PMF.bind_bind]
      refine congrArg _ (funext fun bit => ?_)
      rw [tr_sim _ c q h n hn]
      cases hact : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a sy mv =>
        simp only [SigabaNeo.stepLaw]
        rw [embS_step, stOf_step c a sy mv]
        have hlen' : hlen (c.step a sy mv) h ≤ hlen c h + 1 := by
          unfold hlen
          have : ((c.step a sy mv).channels 0).queryBuffer =
              (c.channels 0).queryBuffer ++ (sy 0).toList := rfl
          rw [this]
          rcases sy 0 with _ | b <;> simp [hdW] <;> omega
        exact ih (c.step a sy mv) h s (by omega) (by omega) N' (by omega)
      | query o nx =>
        have ho : o = 0 := Subsingleton.elim _ _
        subst ho
        simp only [SigabaNeo.stepLaw, histO, PMF.bind_map, PMF.map_bind]
        have hbuf : ((embS (x := x) (T := T) (sSim w₀ q c.tapes.inputPos (R.ouRun c.tapes.output))
            c h (n + 1)).channels 0).queryBuffer = (c.channels 0).queryBuffer := rfl
        rw [hbuf, PMF.bind_bind]
        refine congrArg _ (funext fun r => ?_)
        simp only [Function.comp_apply]
        obtain ⟨N'', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
        have hrec : (embS (x := x) (sSim w₀ q c.tapes.inputPos (R.ouRun c.tapes.output)) c h
            (n + 1)).receive 0 (sTick w₀ nx c.tapes.inputPos (R.ouRun c.tapes.output)) r.1 =
            (⟨⟨some (sTick w₀ nx c.tapes.inputPos (R.ouRun c.tapes.output)), ip1 x, simF R T c h,
              simP R c h (n + 1), []⟩, (c.receive 0 nx r.1).channels⟩ :
                Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x) := by
          refine Config.ext rfl ?_
          rfl
        rw [hrec, SigabaNeo.law_succ_det _ _ N'' _ r.2 rfl
          (action := mkA (tickW kA) none (some (sSim w₀ nx c.tapes.inputPos
            (R.ouRun c.tapes.output)))) (symbol := noSy) (move := noMv) (fun bit => rfl),
          embS_tick]
        have hst' : sSim w₀ nx c.tapes.inputPos (R.ouRun c.tapes.output) =
            stOf (T := T) (c.receive 0 nx r.1) := by
          simp [stOf, Config.receive]
        rw [hst']
        have hlen' : hlen (c.receive 0 nx r.1) (h ++ [(0, (c.channels 0).queryBuffer)]) =
            hlen c h + 1 := by
          unfold hlen
          simp [Config.receive, hdW]
          ring
        exact ih (c.receive 0 nx r.1) _ r.2 (by omega) (by omega) N'' (by omega)

end Sim

/-! ### The clock preparation -/

section Prep

variable {R : Router} {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin 1)) (T : ℕ) (w₀ : List Bool)
  {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

variable (R) in
/-- The state of the relay machine for a state of the preparation (its halt: the start of the
simulation). -/
def liftS (d : Option (Compose.DigitPrep.DState (kA + 5) T)) : Option (BS R kA SA T w₀) :=
  some (match d with
    | some d => .inl d
    | none => sSim w₀ M.initial (ip1 w₀) R.ou0)

variable (R) in
/-- A configuration of the preparation as one of the relay machine. -/
def liftC (d : Config (kA + 5 + 3) Bool (Compose.DigitPrep.DState (kA + 5) T) (Fin 0) x) :
    Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x :=
  ⟨d.tapes.mapState (liftS R M T w₀), fun _ => {}⟩

theorem liftC_step (d : Config (kA + 5 + 3) Bool (Compose.DigitPrep.DState (kA + 5) T) (Fin 0) x)
    (a : Turing.Action (kA + 5 + 3) Bool (Compose.DigitPrep.DState (kA + 5) T)) :
    (liftC R M T w₀ d).step (liftAct R M T w₀ a) noSy noMv =
      liftC R M T w₀ (d.step a Fin.elim0 Fin.elim0) := by
  refine Config.ext ?_ (by funext o; simp [liftC, Config.step, noSy, noMv])
  refine Cfg.ext ?_ rfl rfl rfl rfl
  simp only [liftC, Config.step, Turing.Action.apply, liftAct, Cfg.mapState, liftS]
  cases a.state <;> rfl

/-- **The preparation, in the relay machine.** -/
theorem law_prep : ∀ t (d : Config (kA + 5 + 3) Bool (Compose.DigitPrep.DState (kA + 5) T) (Fin 0) x)
    (s : σ), Compose.Exact (Compose.DigitPrep.dprepTM (kA + 5) T) d t →
    lawB R M T w₀ O t (liftC R M T w₀ d) s =
      (Compose.law (Compose.DigitPrep.dprepTM (kA + 5) T) t d).map
        (fun d' => (liftC R M T w₀ d', s)) := by
  intro t
  induction t with
  | zero =>
    intro d s _
    unfold lawB
    rw [SigabaNeo.law_zero, Compose.law_zero, PMF.pure_map]
  | succ t ih =>
    intro d s hex
    have hlive : d.tapes.state ≠ none := hex.1 0 (by omega) d (by simp)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
    have h1 : Compose.law (Compose.DigitPrep.dprepTM (kA + 5) T) 1 d =
        PMF.pure (d.step (Compose.DigitPrep.dAct (kA + 5) T q d.tapes.workTapeSymbols) Fin.elim0
          Fin.elim0) :=
      Compose.law_one_det _ _ hq _ _ _ (fun _ => rfl)
    have hl : ∀ i, Compose.law (Compose.DigitPrep.dprepTM (kA + 5) T) (i + 1) d =
        Compose.law (Compose.DigitPrep.dprepTM (kA + 5) T) i
          (d.step (Compose.DigitPrep.dAct (kA + 5) T q d.tapes.workTapeSymbols) Fin.elim0
            Fin.elim0) :=
      fun i => by rw [show i + 1 = 1 + i by omega, Compose.law_add, h1, PMF.pure_bind]
    have hex' : Compose.Exact (Compose.DigitPrep.dprepTM (kA + 5) T)
        (d.step (Compose.DigitPrep.dAct (kA + 5) T q d.tapes.workTapeSymbols) Fin.elim0
          Fin.elim0) t :=
      ⟨fun i hi r hr => hex.1 (i + 1) (by omega) r (by rw [hl]; exact hr),
        fun r hr => hex.2 r (by rw [hl]; exact hr)⟩
    unfold lawB
    have hq' : (liftC R M T w₀ d).tapes.state = some (.inl q) := by
      simp [liftC, Cfg.mapState, liftS, hq]
    rw [SigabaNeo.law_succ_det _ _ t _ s hq'
      (action := liftAct R M T w₀ (Compose.DigitPrep.dAct (kA + 5) T q d.tapes.workTapeSymbols))
      (symbol := noSy) (move := noMv) (fun bit => rfl), liftC_step, hl]
    exact ih _ s hex'

theorem liftC_initial (x : List Bool) :
    liftC R M T w₀ ((Compose.DigitPrep.dprepTM (kA + 5) T).initialConfig x) =
      (relayPTM R M T w₀).initialConfig x := rfl

theorem liftC_dFin (x : List Bool) :
    liftC R M T w₀ (Compose.DigitPrep.dFin (x := x) (kA + 5) T T) =
      embS (x := x) (stOf (T := T) (R := R) (M.initialConfig w₀)) (M.initialConfig w₀) [] T := by
  refine Config.ext ?_ (by funext o; rfl)
  refine Cfg.ext ?_ ?_ ?_ ?_ rfl
  · simp only [liftC, Cfg.mapState, liftS, Compose.DigitPrep.dFin, Compose.DigitPrep.gc, embS,
      stOf, MultiTapeMachine.initialConfig, Cfg.init]
    rfl
  · rfl
  · funext j
    simp only [liftC, Cfg.mapState, Compose.DigitPrep.dFin, Compose.DigitPrep.gc,
      Compose.DigitPrep.dF, embS, simF, MultiTapeMachine.initialConfig, Cfg.init, List.map_nil]
    by_cases h : j.val < kA
    · simp [h, show j.val < kA + 5 + 1 by omega, SigabaNeo.AndThen.tapeOfList_nil]
    · by_cases h1 : j.val = kA + 6
      · simp [h, h1]
      · by_cases h2 : j.val < kA + 6
        · have : j.val = kA ∨ j.val = kA + 1 ∨ j.val = kA + 2 ∨ j.val = kA + 3 ∨ j.val = kA + 4 ∨
              j.val = kA + 5 := by omega
          rcases this with e | e | e | e | e | e <;>
            simp [h, e, SigabaNeo.AndThen.tapeOfList_nil, Router.route, Router.routeFrom, hdW, hmW]
        · have e : j.val = kA + 7 := by omega
          simp [h, e]
  · funext j
    simp only [liftC, Cfg.mapState, Compose.DigitPrep.dFin, Compose.DigitPrep.gc,
      Compose.DigitPrep.dP, embS, simP, MultiTapeMachine.initialConfig, Cfg.init]
    by_cases h : j.val < kA
    · simp [h, show j.val < kA + 5 + 1 by omega]
    · by_cases h1 : j.val = kA + 6
      · simp [h, h1]
      · by_cases h2 : j.val < kA + 6
        · have : j.val = kA ∨ j.val = kA + 1 ∨ j.val = kA + 2 ∨ j.val = kA + 3 ∨ j.val = kA + 4 ∨
              j.val = kA + 5 := by omega
          rcases this with e | e | e | e | e | e <;>
            simp [h, e, Router.route, Router.routeFrom, hdW]
        · have e : j.val = kA + 7 := by omega
          simp [h, e]

end Prep

/-! ### The machine and its law -/

/-- The clock of the tape relay for `kA` work tapes and the clock `T`. -/
noncomputable def relayTime (R : Router) (kA T : ℕ) : ℕ :=
  Compose.DigitPrep.dprepTime (kA + 5) T + (2 * T + 1 + finTime T R.xB R.vB)

section Main

variable {R : Router} {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  (M : MultiTapePTM kA Bool SA (Fin 1)) (T : ℕ) (w₀ : List Bool)
  {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))

/-- **The law of the tape relay machine.** -/
theorem law_trelay (hB : R.Bounded) (x : List Bool) (s : σ) :
    ProbOracleComp.runWith O ((relayPTM R M T w₀).runOracle (relayTime R kA T) x) s =
      (ProbOracleComp.runWith (histO O) (M.runOracleConfigFrom T (M.initialConfig w₀)) (s, [])).bind
        (finOfCfg (R := R) O) := by
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, relayTime,
    SigabaNeo.law_add, ← liftC_initial]
  have hrun := Compose.DigitPrep.runs_dprep (kA + 5) T x
  have e := law_prep M T w₀ O _ _ s hrun.1 (R := R)
  unfold lawB at e
  rw [e, hrun.2, PMF.pure_map, PMF.pure_bind, liftC_dFin]
  have := law_sim (M := M) (x := x) O hB T (M.initialConfig w₀) [] s le_rfl
    (by simp [hlen, hdW, MultiTapeMachine.initialConfig]) _ le_rfl
  unfold lawB at this
  rw [← this]
  rfl

end Main

section Cost

variable {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))

/-- **The tape relay machine** of the adversary `A : Machine 1` for the router `R` and the
virtual input `w₀`. -/
noncomputable def trelay (R : Router) (A : Machine 1) (w₀ : List Bool) : Machine 1 :=
  Machine.ofPTMOps (relayPTM R A.machine A.time w₀) (relayTime R A.tapes A.time)

/-- **The law of the tape relay machine**: against any oracle, its output and final oracle state
are those of `A` run on `w₀` against the history oracle, followed by the finisher. -/
theorem runWith_trelay (R : Router) (hB : R.Bounded) (A : Machine 1) (w₀ : List Bool)
    (x : List Bool) (s : σ) :
    (trelay R A w₀).runWith O x s =
      (ProbOracleComp.runWith (histO O) (A.machine.runOracleConfigFrom A.time
          (A.machine.initialConfig w₀)) (s, [])).bind (finOfCfg (R := R) O) := by
  rw [trelay, Machine.runWith_ofPTMOps]
  exact law_trelay A.machine A.time w₀ O hB x s

/-- **The law when the flush does not matter.** -/
theorem runWith_trelay_of_flush (R : Router) (hB : R.Bounded) (A : Machine 1) (w₀ : List Bool)
    (F : Bool → List Bool → List Bool → List (List Bool) → σ → PMF (List Bool × σ))
    (hF : ∀ acc xx v h b s, finLaw O acc xx v h b s = F acc xx v h s) (x : List Bool) (s : σ) :
    (trelay R A w₀).runWith O x s =
      (A.runWith (histO O) w₀ (s, [])).bind fun r =>
        F (R.acc (R.ouRun r.1)) (R.xw r.1) (R.vw r.1) (r.2.2.map Prod.snd) r.2.1 := by
  rw [runWith_trelay O R hB A w₀ x s, Machine.runWith, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, PMF.bind_map]
  exact congrArg _ (funext fun r => hF _ _ _ _ _ _)

/-- Against an oracle with a trivial state the finisher does not depend on the flush. -/
theorem finLaw_unit (O : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (acc : Bool)
    (xx v : List Bool) (h : List (List Bool)) (b : List Bool) (s : Unit) :
    finLaw O acc xx v h b s =
      if acc then (if xx ∈ h then PMF.pure ([false], ())
        else (O (0, xx) ()).map fun r2 => ([decide (r2.1 = v)], r2.2))
      else PMF.pure ([false], ()) := by
  unfold finLaw
  split_ifs
  · rfl
  · have e : (fun r1 : List Bool × Unit => (O (0, xx) r1.2).map fun r2 =>
        ([decide (r2.1 = v)], r2.2)) = fun _ => (O (0, xx) ()).map fun r2 =>
          ([decide (r2.1 = v)], r2.2) := rfl
    rw [e]
    exact PMF.bind_const _ _
  · rfl

/-- The states per state of the adversary: virtual input heads, router states, the tick flag. -/
def kSim (R : Router) (wl : ℕ) : ℕ := (wl + 2) * Fintype.card R.Ou * 2

theorem card_FinS : Fintype.card FinS = 20 := by
  simp [FinS, Fintype.card_sum, Fintype.card_prod]

theorem states_trelay (R : Router) (A : Machine 1) (w₀ : List Bool) :
    (trelay R A w₀).states =
      ((Inline.clockDigits (A.tapes + 5) A.time).length + 6) + A.states * kSim R w₀.length + 20 := by
  simp only [trelay, Machine.states_ofPTMOps, BS, SimS, Fintype.card_sum, Fintype.card_prod,
    Compose.DigitPrep.card_DState, Fintype.card_fin, Fintype.card_bool, kSim, card_FinS,
    Inline.LStep.card]
  ring

theorem tapes_trelay (R : Router) (A : Machine 1) (w₀ : List Bool) :
    (trelay R A w₀).tapes = A.tapes + 5 + 3 := rfl

theorem time_trelay_le (R : Router) (A : Machine 1) (w₀ : List Bool) :
    (trelay R A w₀).time ≤ (R.xB + 15) * A.time + 5 * R.xB + 3 * R.vB + 30 := by
  have h1 := Compose.DigitPrep.dprepTime_le (A.tapes + 5) A.time
  have h2 := SigabaNeo.clockDigits_length_le_size (A.tapes + 5) A.time
  have h3 := SigabaNeo.size_le_self' A.time
  simp only [trelay, Machine.time_ofPTMOps, relayTime, finTime]
  nlinarith

/-- The constant of the description length. -/
noncomputable def kDesc (R : Router) (wl : ℕ) : ℕ :=
  42515280 * (kSim R wl + 26) * (22 + Nat.size (kSim R wl + 26))

theorem descLen_trelay_le (R : Router) (A : Machine 1) (w₀ : List Bool) :
    (trelay R A w₀).descLen ≤ kDesc R w₀.length * A.cost := by
  have hcore := SigabaNeo.digit_core_aux (A.tapes + 5) A.states A.time
    (Inline.clockDigits (A.tapes + 5) A.time).length (1458 * A.cost) A.one_le_states'
    (by unfold Machine.cost; omega)
    (by
      have hd := A.descLen_ge
      have hc : A.descLen ≤ A.cost := by unfold Machine.cost; omega
      have hk : 4 + 4 * (A.tapes + 5) + Nat.size A.states ≤
          6 * (4 + 4 * A.tapes + Nat.size A.states) := by omega
      calc 6 * A.states * 3 ^ (A.tapes + 5) * (4 + 4 * (A.tapes + 5) + Nat.size A.states)
          ≤ 6 * A.states * (3 ^ A.tapes * 243) * (6 * (4 + 4 * A.tapes + Nat.size A.states)) := by
            rw [pow_add]; gcongr; norm_num
        _ = 1458 * (6 * A.states * 3 ^ A.tapes * (4 + 4 * A.tapes + Nat.size A.states)) := by ring
        _ ≤ 1458 * A.cost := by gcongr; omega)
    (SigabaNeo.clockDigits_length_le_size _ _) (SigabaNeo.clockDigits_mul_le _ _)
    (SigabaNeo.clockDigits_length_digits _ _)
  have hs := A.one_le_states'
  rw [Machine.descLen, states_trelay, tapes_trelay]
  unfold kDesc
  generalize (Inline.clockDigits (A.tapes + 5) A.time).length = h at *
  generalize A.cost = X at *
  generalize A.states = s at *
  generalize A.tapes = k at *
  generalize kSim R w₀.length = a
  set K := a + 26 with hK
  set C := 22 + Nat.size K with hC
  set u := k + 5 + 1 + Nat.size s + h with hu
  set S := h + 6 + s * a + 20 with hSdef
  have hS : S ≤ (s + h) * K := by
    rw [hSdef, hK]; nlinarith
  have hsize : Nat.size S ≤ Nat.size s + h + 1 + Nat.size K := by
    have e1 := Nat.size_le_size hS
    have e2 := SigabaNeo.size_mul_le' (s + h) K
    have e3 := SigabaNeo.size_add_le' s h
    have e4 := SigabaNeo.size_le_self' h
    omega
  have hE : Machine.entryBits (k + 5 + 3) S 1 ≤ C * u := by
    unfold Machine.entryBits
    have hs1 : Nat.size 1 = 1 := by decide
    rw [hs1]
    have hu1 : 1 ≤ u := by omega
    have : C * u = C + C * (u - 1) := by
      obtain ⟨v, hv⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      rw [hv, Nat.add_sub_cancel]; ring
    have h21 : 22 * (u - 1) ≤ C * (u - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  calc 6 * S * 3 ^ (k + 5 + 3) * 3 ^ 1 * Machine.entryBits (k + 5 + 3) S 1
      ≤ 6 * ((s + h) * K) * 3 ^ (k + 5 + 3) * 3 ^ 1 * (C * u) := by gcongr
    _ = 486 * K * C * (3 ^ (k + 5) * (s + h) * u) := by rw [pow_add (3 : ℕ) (k + 5) 3]; ring
    _ ≤ 486 * K * C * (60 * (1458 * X)) := by gcongr
    _ = 42515280 * K * C * X := by ring

/-- **The cost factor of the tape relay.** -/
noncomputable def tFactor (R : Router) (wl : ℕ) : ℕ := 6 * R.xB + 3 * R.vB + 45 + kDesc R wl

/-- **The cost of the tape relay machine** is linear in that of the adversary. -/
theorem cost_trelay_le (R : Router) (A : Machine 1) (w₀ : List Bool) :
    (trelay R A w₀).cost ≤ tFactor R w₀.length * A.cost := by
  have ht := time_trelay_le R A w₀
  have hd := descLen_trelay_le R A w₀
  have h1 := A.one_le_cost
  have hT : A.time ≤ A.cost := by unfold Machine.cost; omega
  rw [Machine.cost, tFactor]
  nlinarith

end Cost

end Foundations.TRelay
