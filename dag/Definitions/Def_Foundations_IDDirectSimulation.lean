import Definitions.Def_Foundations_IDDirectOracle

/-! # Coupling a three-channel direct game to its physical replay
At every stopped configuration, each successful challenge-response pair in
the game is dominated by the mass of that exact framed output on the tape. -/
namespace Foundations.IDDirectBridge
open SigabaNeo Cslib Turing MultiTapeMachine SchnorrID RewindKit CoinLog StopSim
open scoped ENNReal

noncomputable def read (w : W) : Option (W × W) :=
  (wdec w).bind fun v => if w=encodeTuple [v.1,v.2] then some v else none
theorem read_pass (c z : W) : read (encodeTuple [c,z])=some (c,z) := by simp [read,wdec_encodeTuple]
theorem exact_pass {w c z : W} (h : read w=some (c,z)) : w=encodeTuple [c,z] := by
  unfold read at h;cases eq : wdec w with
  | none => simp [eq] at h
  | some v => simp only [eq,Option.bind_some] at h;split at h <;> simp_all
def Coupled {k n : ℕ} {x : List Bool}
    (O : Q3 → StateT (RState × Option (List Bool)) PMF (List Bool))
    (prog : Split.Prog Q3 (List Bool) (List Bool)) (s₀ : RState × Option (List Bool))
    (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (cfg : Config k Bool (Fin n) Empty x) : Prop :=
  ∃ J : PMF (Split.Outcome Q3 (List Bool) (RState × Option (List Bool)) (List Bool) ×
      (Config k Bool (Fin n) Empty x × ℕ)),
    J.map Prod.fst = Split.splitRun O (stopR stopQ) prog s₀ ∧
    J.map Prod.snd = stopRun N stop T cfg ∧
    ∀ z ∈ J.support, ∀ v, ((Split.resume O z.1).map wd) (some v) ≤
      ((contLaw N z.2.2 z.2.1).map fun y => read y.tapes.output) (some v)

def Stops (keep : W → W) (p : ID.Params) (vk : W) (ℓ : ℕ) {k n : ℕ} (A : Machine 3) (N : MultiTapePTM k Bool (Fin n))
    (Rel2 : Chal ℓ → Config A.tapes Bool (Fin A.states) (Fin 3) (IDClosedRewind.input p vk) → ℕ → RState →
      Config k Bool (Fin n) Empty vk → ℕ → Prop)
    (qq : Q3) (st : RState × Option (List Bool))
    (kk : List Bool → Split.Prog Q3 (List Bool) (List Bool))
    (c' : Config k Bool (Fin n) Empty vk) (t' : ℕ) : Prop :=
  ∀ c : Chal ℓ, ∃ (m : ℕ) (c'' : Config k Bool (Fin n) Empty vk) (t'' : ℕ),
    t' = ℓ + (t'' + m) ∧
    DetPath N (fun _ => false) m (N.runClosedConfigFromCoins (List.ofFn c) c') c'' ∧
    ∃ (cA : Config A.tapes Bool (Fin A.states) (Fin 3) (IDClosedRewind.input p vk)) (f : ℕ),
      kk (ansF qq st.1 c) = progC A.machine f cA ∧ Rel2 c cA f (update keep qq st.1 c) c'' t''

def Simulation (keep : W → W) (p : ID.Params) (vk sk : W) (impl : Impl ID.sig) (ℓ : ℕ) {k n : ℕ} (A : Machine 3) (N : MultiTapePTM k Bool (Fin n))
    (stop : Fin n → Bool) (T : ℕ) : Prop :=
  ∃ (Rel : Config A.tapes Bool (Fin A.states) (Fin 3) (IDClosedRewind.input p vk) → ℕ →
      RState × Option (List Bool) → Config k Bool (Fin n) Empty vk → ℕ → Prop)
    (Rel2 : Chal ℓ → Config A.tapes Bool (Fin A.states) (Fin 3) (IDClosedRewind.input p vk) → ℕ → RState →
      Config k Bool (Fin n) Empty vk → ℕ → Prop),
    Rel (A.machine.initialConfig (IDClosedRewind.input p vk)) A.time (({}, none), none)
      (N.initialConfig vk) T ∧
    PreSim A.machine N stop (recO (orec p impl vk sk) stopQ) (stopR stopQ) Rel
      (Stops keep p vk ℓ A N Rel2) ∧
    ∀ c : Chal ℓ, PostSim A.machine N (orec p impl vk sk) (Rel2 c) (gC c)
      (fun y => read y.tapes.output)

variable (keep : W → W) (good : W → W → W → Prop) {p : ID.Params} {vk : W} (sk : W) {impl : Impl ID.sig} {ℓ : ℕ}
theorem absent (c : Chal ℓ) (o u : List Bool) :
    gC c (o, after keep u c true none) = none := by
  simp [gC, after]

theorem present (c : Chal ℓ) (o u : List Bool) (pend : Bool) (wz : Option (List Bool)) :
    gC c (o, after keep u c pend wz) =
      if wz.isSome then some (List.ofFn c, wz.getD []) else none := rfl

theorem specification (hl : Laws p impl ℓ vk keep good) (A : Machine 3) {k n : ℕ}
    (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (h : MachSim A (IDClosedRewind.input p vk) vk ℓ N stop T) : Simulation keep p vk sk impl ℓ A N stop T := by
  refine ⟨fun cA f s cN t => ∃ imp, s = preSt imp ∧ h.R cA f imp cN t,
    fun c cA f s cN t => (∃ u, s = after keep u c true none ∧ h.R2 c cA f cN t) ∨
      (∃ u wz z, s = after keep u c false wz ∧ (wz = none ∨ wz = some z) ∧
        cN.tapes.state = none ∧ cN.tapes.output = encodeTuple [List.ofFn c, z] ∧ f ≤ t),
    ⟨false, preSt_init.symm, h.init⟩, ?_, ?_⟩
  · -- before the attempt
    refine ⟨?_, ?_, ?_⟩
    · rintro cA f s cN t q b c' ⟨imp, rfl, hr⟩ hq hs
      exact reach_mono N (h.step cA f imp cN t q b c' hr hq hs) fun c' t' hr' => ⟨imp, rfl, hr'⟩
    · rintro cA f s cN t q b ⟨o, w⟩ g ⟨imp, rfl, hr⟩ hq hs hst
      refine ⟨[], preSt (imp || decide ((o, w).1 = 0)),
        recO_preSt p impl vk sk (o, w) imp hst, ?_⟩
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
        exact ⟨w, by rw [update_pre], hr2⟩
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · -- the end of the run
      rintro cA f s cN t v (⟨u, rfl, -⟩ | ⟨u, wz, z, rfl, hwz, hh, ho, -⟩) - hg
      · rw [absent] at hg; exact absurd hg (by simp)
      · intro yN hy
        rw [contLaw_halted N t cN hh yN hy, ho, read_pass]
        rw [present] at hg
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
      · rw [post keep good hl sk u c true none (fun _ => rfl) (o, w)]
        by_cases ho2 : o = 2
        · subst ho2
          rcases hz : finZ w with _ | z
          · refine ⟨[], after keep u c true none, ?_, ?_⟩
            · simp [answer, hz]
            · exact reachC_mono N (h.query2 c cA f cN t q b 2 w gg hr hq hs fun _ => hz)
                fun c' t' hr' => Or.inl ⟨u, rfl, hr'⟩
          · classical
            have hwz : (if (none : Option (List Bool)) = none ∧ good u (List.ofFn c) z then
                some z else none) = none ∨ (if (none : Option (List Bool)) = none ∧
                good u (List.ofFn c) z then some z else none) = some z := by
              split_ifs <;> simp
            refine ⟨encBit (decide (good u (List.ofFn c) z)),
              after keep u c false (if (none : Option (List Bool)) = none ∧
                good u (List.ofFn c) z then some z else none), ?_,
              reachC_mono N (h.finish c cA f cN t q b w gg z hr hq hs hz)
                fun c' t' hc' => Or.inr ⟨u, _, z, rfl, hwz, hc'.1, hc'.2.1, hc'.2.2⟩⟩
            simp only [answer, hz, true_and, if_true]
        · refine ⟨[], after keep u c true none, ?_, ?_⟩
          · simp [answer, ho2]
          · exact reachC_mono N (h.query2 c cA f cN t q b o w gg hr hq hs fun h2 => absurd h2 ho2)
              fun c' t' hr' => Or.inl ⟨u, rfl, hr'⟩
      · rw [post keep good hl sk u c false wz (fun h => by simp at h) (o, w)]
        refine ⟨[], after keep u c false wz, by simp [answer], ?_⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        exact reachC_halted N cN hh t' b _ (Or.inr ⟨u, wz, z, rfl, hwz, hh, ho, by omega⟩)

theorem coupling (hl : Laws p impl ℓ vk keep good) (A : Machine 3) {k n : ℕ}
    (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (hs : Simulation keep p vk sk impl ℓ A N stop T) :
    Coupled (recO (orec p impl vk sk) stopQ) (progOf p A vk)
      (({}, none), none) N stop T (N.initialConfig vk) := by
  obtain ⟨Rel, Rel2, hinit, hpre, hpost⟩ := hs
  obtain ⟨J, h1, h2, h3⟩ := coupling_of_preSim hpre A.time _ _ _ _ hinit
  rw [progC_init] at h1
  refine ⟨J, h1, h2, ?_⟩
  intro z hz v
  have hz1 : z.1 ∈ (Split.splitRun (recO (orec p impl vk sk) stopQ) (stopR stopQ)
      (progOf p A vk) (({}, none), none)).support := by
    rw [show progOf p A vk = A.machine.runOracle A.time (IDClosedRewind.input p vk) from rfl, ← h1,
      PMF.support_map]
    exact ⟨z, hz, rfl⟩
  have hS := h3 z hz
  obtain ⟨o, ⟨cN, t'⟩⟩ := z
  simp only at hz1 hS ⊢
  rw [splitRun_recO, PMF.support_map] at hz1
  obtain ⟨o', ho', rfl⟩ := hz1
  rcases o' with ⟨a, s⟩ | ⟨q, s, kk⟩
  · -- the run ended before the attempt: nothing is won
    simp only [liftO, Split.resume, PMF.pure_map, PMF.pure_apply]
    simp [wd]
  · obtain ⟨h0, hst⟩ := inv_of_inr p impl _ _ _ q s kk ho'
    have hSt := hS q (s, none) kk rfl
    simp only [liftO]
    rw [resume_recO_inr (orec p impl vk sk) stopQ q s kk hst,
      IDDirectBridge.stop keep good hl sk q s h0 hst, PMF.bind_map, PMF.map_bind]
    -- the right side: the challenge coins, then the continuation
    have hc : ∀ c : Chal ℓ, ∃ (m : ℕ) (c'' : Config k Bool (Fin n) Empty vk) (t'' : ℕ),
        t' = ℓ + (t'' + m) ∧
        DetPath N (fun _ => false) m (N.runClosedConfigFromCoins (List.ofFn c) cN) c'' ∧
        ∃ (cA : Config A.tapes Bool (Fin A.states) (Fin 3) (IDClosedRewind.input p vk)) (f : ℕ),
          kk (ansF q s c) = progC A.machine f cA ∧ Rel2 c cA f (update keep q s c) c'' t'' := hSt
    have hR : contLaw N t' cN = (Probability.PMF.uniformOfFintype (Chal ℓ)).bind fun c =>
        contLaw N (t' - ℓ) (N.runClosedConfigFromCoins (List.ofFn c) cN) := by
      have ht : t' = ℓ + (t' - ℓ) := by
        obtain ⟨m, -, t'', h, -⟩ := hc (fun _ => false); omega
      conv_lhs => rw [ht]
      rw [contLaw_add, BitString.uniformList, PMF.bind_map]
      rfl
    rw [hR, PMF.map_bind]
    refine bind_le_bind _ _ _ _ _ fun c => ?_
    obtain ⟨m, c'', t'', ht, hd, cA, f, hk, hr⟩ := hc c
    rw [show t' - ℓ = t'' + m by omega, contLaw_detPath N _ t'' m _ _ hd]
    simp only [Function.comp_apply, PMF.map_comp]
    have hg : (wd ∘ fun x : List Bool × RState => (x.1, (x.2, some (ansF q s c)))) = gC c := by
      funext x; exact wd_ansF q s c x
    rw [hg, hk]
    exact dom_of_postSim (hpost c) f cA _ c'' t'' hr v

theorem physical (hl : Laws p impl ℓ vk keep good) (A : Machine 3) :
    Coupled (recO (orec p impl vk sk) stopQ) (progOf p A vk) (({},none),none)
      (IDClosedRewind.source p ℓ A) (IDClosedRewind.mark p ℓ A) (IDClosedRewind.clock p ℓ vk.length A)
      ((IDClosedRewind.source p ℓ A).initialConfig vk) :=
  coupling keep good sk hl A _ _ _ (specification keep good sk hl A _ _ _
    (IDClosedRewind.simulation p ℓ vk.length A vk rfl).some)
end Foundations.IDDirectBridge
