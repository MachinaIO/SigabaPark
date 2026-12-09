import Definitions.Def_Foundations_SchnorrID_SimSpecOracle

/-!
# Schnorr identification: the closed simulator as an oracle-free machine specification

Support for `Foundations.SchnorrID.simSpec_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1,
pp. 757–760, under `LawsC`). The step specification `SimSpec` (`Def_Foundations_SchnorrID_SimSpec`)
is stated against the recording challenger. With its answers made explicit
(`Def_Foundations_SchnorrID_SimSpecOracle`) the closed simulator `N` needs **no group arithmetic
at all**:

* before the attempt every answer is `[]`; only the flag "impersonation begun" (a channel-`0`
  query) matters, and the attempt is the first channel-`1` query with the flag set;
* at the attempt with challenge `c` the answer is `encodeTuple [unary 0, c]` (`ansF`);
* after the attempt every answer is `[]` except that of the first verifier-finish query
  (channel `2`, `finZ w = some z`), which ends the attempt. Its answer (whether `Acc` holds) need
  not be computed: once it is made, the game is won exactly when it accepted, and the recorded
  response is then `z`, so `N` may **write `encodeTuple [c, z]` at once and halt** — when the
  attempt was rejected, nothing is required of `N`'s output (`gC` is `none`).

`MachSim A x y ℓ N stop T` is that oracle-free specification of a closed machine `N` (on input
`y`) simulating `A : Machine 3` (on input `x`): relations `R` (before the attempt, with the flag)
and `R2 c` (after the attempt with challenge `c`), related at the start, and the step conditions

* `step`, `query`, `attempt` (with the same coin, then coin-independent steps, as in
  `StopSim.Reach`): an ordinary step; a query that is not the attempt, answered `[]` and setting
  the flag on channel `0`; the attempt, leading `N` to a stopping state from which `ℓ` coin steps
  on `c` and coin-independent steps reach `R2 c` with the answer `encodeTuple [unary 0, c]`;
* `step2`, `query2`, `finish` (as in `StopSim.ReachC`): an ordinary step; a query other than a
  well-formed verifier finish, answered `[]`; a verifier finish `w` with `finZ w = some z`, after
  which `N` has halted with the output `encodeTuple [c, z]` and at least `f` steps left.

## Main results

* **`simSpec_of_machSim`**: under `LawsC`, `MachSim A (inA P p α) (P.elt α) ℓ N stop T` gives
  `SimSpec P p impl ℓ A α N stop T` (`Rel` = `R` at `preSt imp`; `Rel2 c` = `R2 c` at
  `postSt u c true none`, or `N` halted with `encodeTuple [c, z]` at `postSt u c false wz`,
  `wz ∈ {none, some z}`).
* **`MachSim.ren`** (`Def_Foundations_SchnorrID_SimMachRen`): `MachSim` is invariant under renaming the states of `N` (`renPTM N e`),
  so `N` may be built over any finite state type; `cost_ofPTM_ren`: the renaming keeps the cost.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib Turing MultiTapeMachine RewindKit CoinLog StopSim
open scoped ENNReal

/-! ### The oracle-free specification -/

/-- **The oracle-free step specification** of a closed machine `N` (input `y`, stopping states
`stop`, clock `T`) simulating `A : Machine 3` on `x` against the Schnorr direct-attack challenger
(answers made explicit, see the module docstring). -/
structure MachSim {k : ℕ} {S : Type} (A : Machine 3) (x y : List Bool) (ℓ : ℕ)
    (N : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ) where
  /-- The relation before the attempt, with the flag "impersonation begun". -/
  R : Config A.tapes Bool (Fin A.states) (Fin 3) x → ℕ → Bool → Config k Bool S Empty y → ℕ →
    Prop
  /-- The relation after the attempt with challenge `c`, before the verifier finish. -/
  R2 : Chal ℓ → Config A.tapes Bool (Fin A.states) (Fin 3) x → ℕ → Config k Bool S Empty y →
    ℕ → Prop
  init : R (A.machine.initialConfig x) A.time false (N.initialConfig y) T
  step : ∀ cA f imp cN t q b c', R cA (f + 1) imp cN t → cA.tapes.state = some q →
    stepO A.machine cA q b = .inl c' → Reach N stop cN t b (R c' f imp)
  query : ∀ cA f imp cN t q b (o : Fin 3) w g, R cA (f + 1) imp cN t →
    cA.tapes.state = some q → stepO A.machine cA q b = .inr ((o, w), g) → (o = 1 → imp = false) →
    Reach N stop cN t b (R (g []) f (imp || decide (o = 0)))
  attempt : ∀ cA f cN t q b w g, R cA (f + 1) true cN t → cA.tapes.state = some q →
    stepO A.machine cA q b = .inr ((1, w), g) →
    Reach N stop cN t b fun c' t' => (∃ q', c'.tapes.state = some q' ∧ stop q' = true) ∧
      ∀ c : Chal ℓ, ∃ (m : ℕ) (c'' : Config k Bool S Empty y) (t'' : ℕ), t' = ℓ + (t'' + m) ∧
        DetPath N (fun _ => false) m (N.runClosedConfigFromCoins (List.ofFn c) c') c'' ∧
        R2 c (g (encodeTuple [unary 0, List.ofFn c])) f c'' t''
  step2 : ∀ c cA f cN t q b c', R2 c cA (f + 1) cN t → cA.tapes.state = some q →
    stepO A.machine cA q b = .inl c' → ReachC N cN t b (R2 c c' f)
  query2 : ∀ c cA f cN t q b (o : Fin 3) w g, R2 c cA (f + 1) cN t → cA.tapes.state = some q →
    stepO A.machine cA q b = .inr ((o, w), g) → (o = 2 → finZ w = none) →
    ReachC N cN t b (R2 c (g []) f)
  finish : ∀ c cA f cN t q b w g z, R2 c cA (f + 1) cN t → cA.tapes.state = some q →
    stepO A.machine cA q b = .inr ((2, w), g) → finZ w = some z →
    ReachC N cN t b fun c' t' => c'.tapes.state = none ∧
      c'.tapes.output = encodeTuple [List.ofFn c, z] ∧ f ≤ t'

/-! ### Generic facts on closed steps -/

section Closed

variable {k : ℕ} {S : Type} {y : List Bool} (N : MultiTapePTM k Bool S)

theorem stepB_halted (b : Bool) (c : Config k Bool S Empty y) (h : c.tapes.state = none) :
    stepB N b c = c := by
  simp only [stepB, MultiTapeMachine.step, h]

theorem runClosed_halted (cs : List Bool) (c : Config k Bool S Empty y)
    (h : c.tapes.state = none) : N.runClosedConfigFromCoins cs c = c := by
  induction cs generalizing c with
  | nil => rfl
  | cons b cs ih =>
    simp only [MultiTapePTM.runClosedConfigFromCoins, List.foldl_cons] at ih ⊢
    have h1 : (N.withCoin b).step c = c := stepB_halted N b c h
    rw [h1]
    exact ih c h

theorem contLaw_halted (t : ℕ) (c : Config k Bool S Empty y) (h : c.tapes.state = none) :
    ∀ z ∈ (contLaw N t c).support, z = c := by
  intro z hz
  rw [contLaw, PMF.support_map] at hz
  obtain ⟨cs, -, rfl⟩ := hz
  exact runClosed_halted N cs c h

theorem reachC_halted (c : Config k Bool S Empty y) (h : c.tapes.state = none) (t : ℕ) (b : Bool)
    (P : Config k Bool S Empty y → ℕ → Prop) (hP : P c t) : ReachC N c (t + 1) b P :=
  ⟨0, c, t, by omega, by rw [DetPath, stepB_halted N b c h], hP⟩

theorem reach_mono {stop : S → Bool} {c : Config k Bool S Empty y} {t : ℕ} {b : Bool}
    {P Q : Config k Bool S Empty y → ℕ → Prop} (h : Reach N stop c t b P)
    (hPQ : ∀ c' t', P c' t' → Q c' t') : Reach N stop c t b Q := by
  obtain ⟨hl, n, c', t', ht, hd, hp⟩ := h
  exact ⟨hl, n, c', t', ht, hd, hPQ _ _ hp⟩

theorem reachC_mono {c : Config k Bool S Empty y} {t : ℕ} {b : Bool}
    {P Q : Config k Bool S Empty y → ℕ → Prop} (h : ReachC N c t b P)
    (hPQ : ∀ c' t', P c' t' → Q c' t') : ReachC N c t b Q := by
  obtain ⟨n, c', t', ht, hd, hp⟩ := h
  exact ⟨n, c', t', ht, hd, hPQ _ _ hp⟩

end Closed

/-! ### From the oracle-free specification to `SimSpec` -/

variable {P : ZpParams} {p : ID.Params} {impl : Impl ID.sig} {ℓ : ℕ}

theorem ansF_preSt (q : Q3) (c : Chal ℓ) :
    ansF q (preSt true).1 c = encodeTuple [unary 0, List.ofFn c] := rfl

theorem gC_postSt_true (c : Chal ℓ) (o u : List Bool) :
    gC c (o, postSt P u c true none) = none := by
  simp [gC, postSt]

theorem gC_postSt (c : Chal ℓ) (o u : List Bool) (pend : Bool) (wz : Option (List Bool)) :
    gC c (o, postSt P u c pend wz) =
      if wz.isSome then some (List.ofFn c, wz.getD []) else none := rfl

/-- **The oracle-free specification gives `SimSpec`.** -/
theorem simSpec_of_machSim {t₀ : ℕ} (hl : LawsC P p ℓ t₀ impl) (A : Machine 3) (α : ℕ) {k n : ℕ}
    (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (h : MachSim A (inA P p α) (P.elt α) ℓ N stop T) : SimSpec P p impl ℓ A α N stop T := by
  refine ⟨fun cA f s cN t => ∃ imp, s = preSt imp ∧ h.R cA f imp cN t,
    fun c cA f s cN t => (∃ u, s = postSt P u c true none ∧ h.R2 c cA f cN t) ∨
      (∃ u wz z, s = postSt P u c false wz ∧ (wz = none ∨ wz = some z) ∧
        cN.tapes.state = none ∧ cN.tapes.output = encodeTuple [List.ofFn c, z] ∧ f ≤ t),
    ⟨false, preSt_init.symm, h.init⟩, ?_, ?_⟩
  · -- before the attempt
    refine ⟨?_, ?_, ?_⟩
    · rintro cA f s cN t q b c' ⟨imp, rfl, hr⟩ hq hs
      exact reach_mono N (h.step cA f imp cN t q b c' hr hq hs) fun c' t' hr' => ⟨imp, rfl, hr'⟩
    · rintro cA f s cN t q b ⟨o, w⟩ g ⟨imp, rfl, hr⟩ hq hs hst
      refine ⟨[], preSt (imp || decide ((o, w).1 = 0)),
        recO_preSt p impl (vkOf P α) (sc P α) (o, w) imp hst, ?_⟩
      have h1 : o = 1 → imp = false := by
        intro ho; rw [stopR_preSt] at hst; subst ho; simpa using hst
      exact reach_mono N (h.query cA f imp cN t q b o w g hr hq hs h1) fun c' t' hr' =>
        ⟨_, rfl, hr'⟩
    · rintro cA f s cN t q b ⟨o, w⟩ g ⟨imp, rfl, hr⟩ hq hs hst
      rw [stopR_preSt] at hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      obtain ⟨ho, rfl⟩ := hst
      obtain rfl : o = 1 := ho
      refine reach_mono N (h.attempt cA f cN t q b w g hr hq hs) fun c' t' ⟨hstop, hc⟩ => ⟨hstop, ?_⟩
      intro c
      obtain ⟨m, c'', t'', ht, hd, hr2⟩ := hc c
      refine ⟨m, c'', t'', ht, hd, g (encodeTuple [unary 0, List.ofFn c]), f, ?_, ?_⟩
      · rw [ansF_preSt]
      · left
        exact ⟨w, by rw [updFC_preSt], hr2⟩
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · -- the end of the run
      rintro cA f s cN t v (⟨u, rfl, -⟩ | ⟨u, wz, z, rfl, hwz, hh, ho, -⟩) - hg
      · rw [gC_postSt_true] at hg; exact absurd hg (by simp)
      · intro yN hy
        rw [contLaw_halted N t cN hh yN hy, ho, wdec_encodeTuple]
        rw [gC_postSt] at hg
        rcases hwz with rfl | rfl
        · simp at hg
        · simp only [Option.isSome_some, ite_true, Option.getD_some, Option.some.injEq] at hg
          rw [hg]
    · rintro cA f s cN t q b c' (⟨u, rfl, hr⟩ | ⟨u, wz, z, rfl, hwz, hh, ho, hf⟩) hq hs
      · exact reachC_mono N (h.step2 c cA f cN t q b c' hr hq hs) fun c' t' hr' =>
          Or.inl ⟨u, rfl, hr'⟩
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        exact reachC_halted N cN hh t' b _ (Or.inr ⟨u, wz, z, rfl, hwz, hh, ho, by omega⟩)
    · rintro cA f s cN t q b ⟨o, w⟩ gg (⟨u, rfl, hr⟩ | ⟨u, wz, z, rfl, hwz, hh, ho, hf⟩) hq hs
      · rw [orec_postSt hl α u c true none (fun _ => rfl) (o, w)]
        by_cases ho2 : o = 2
        · subst ho2
          rcases hz : finZ w with _ | z
          · refine ⟨[], postSt P u c true none, ?_, ?_⟩
            · simp [postAns, hz]
            · exact reachC_mono N (h.query2 c cA f cN t q b 2 w gg hr hq hs fun _ => hz)
                fun c' t' hr' => Or.inl ⟨u, rfl, hr'⟩
          · classical
            have hwz : (if (none : Option (List Bool)) = none ∧ Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z then
                some z else none) = none ∨ (if (none : Option (List Bool)) = none ∧
                Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z then some z else none) = some z := by
              split_ifs <;> simp
            refine ⟨encBit (decide (Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z)),
              postSt P u c false (if (none : Option (List Bool)) = none ∧
                Acc P (Schnorr.gen P ^ α).val u (List.ofFn c) z then some z else none), ?_,
              reachC_mono N (h.finish c cA f cN t q b w gg z hr hq hs hz)
                fun c' t' hc' => Or.inr ⟨u, _, z, rfl, hwz, hc'.1, hc'.2.1, hc'.2.2⟩⟩
            simp only [postAns, hz, true_and, if_true]
        · refine ⟨[], postSt P u c true none, ?_, ?_⟩
          · simp [postAns, ho2]
          · exact reachC_mono N (h.query2 c cA f cN t q b o w gg hr hq hs fun h2 => absurd h2 ho2)
              fun c' t' hr' => Or.inl ⟨u, rfl, hr'⟩
      · rw [orec_postSt hl α u c false wz (fun h => by simp at h) (o, w)]
        refine ⟨[], postSt P u c false wz, by simp [postAns], ?_⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        exact reachC_halted N cN hh t' b _ (Or.inr ⟨u, wz, z, rfl, hwz, hh, ho, by omega⟩)

end SchnorrID
end Foundations
