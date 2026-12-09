import Definitions.Def_Foundations_Cascade_Eager
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# NMAC (Theorem 6.7): a random function after a keyed hash, identical until a collision

Boneh–Shoup (v0.6), Theorem 6.5 (p. 231) via PRF(UHF) composition (Section 7.3.1, p. 265), used
for NMAC (Theorem 6.7, p. 233). After the first PRF hop, NMAC's answers are `f(H(xs))` for a
random function `f` and the keyed hash `H(xs) = F*(k₁, xs) ‖ fpad`. This file proves, for any
hash `K : X^{≤ℓ} → D` (with `D` finite):

* `colO_eq_eager` (**lazy sampling**): the challenger of Attack Game 4.2 on `X^{≤ℓ}` answering
  `f(K(xs))` for an eager `f ←R Funs[D, Y]` gives `A` the output law of the lazy challenger
  `colO`: a new input `xs` gets the recorded answer of an earlier input `e` with `K(e) = K(xs)`
  if there is one, and a fresh uniform answer otherwise.
* `colO_untilBad` (**identical until a collision**): `colO` and the challenger with fresh answers
  for every new input (Experiment 1) agree until two recorded inputs collide under `K`; hence
  (`colO_abs_sub_le`) their probabilities of output `1` differ by at most the probability of a
  collision among the inputs of the run with fresh answers.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.NMAC

open SigabaNeo Cslib Foundations.Cascade
open scoped ENNReal

/-- The table of the challenger on `X^{≤ℓ}`. -/
abbrev VTab := List (List (List Bool) × List Bool)

section Collide

variable {D : Type} [Fintype D] [DecidableEq D] (p : PrefixFreePRF.Params)
  (K : List (List Bool) → D)

open Classical in
/-- **The lazy challenger of `f ∘ K`.** -/
noncomputable def colO : Fin 1 × List Bool → StateT VTab PMF (List Bool) := fun q st =>
  match decodeBy PrefixFreePRF.tupleEmb q.2 with
  | some xs =>
    if PrefixFreePRF.IsInput p xs then
      match st.find? (fun e => decide (e.1 = xs)) with
      | some e => PMF.pure (e.2, st)
      | none =>
        match st.find? (fun e => decide (K e.1 = K xs)) with
        | some e => PMF.pure (e.2, st ++ [(xs, e.2)])
        | none => (uniformWord p.outLen).map fun y => (y, st ++ [(xs, y)])
    else PMF.pure ([], st)
  | none => PMF.pure ([], st)

/-- The eager answers `f(K(xs))`. -/
noncomputable def eagerK (R : D → Fin p.outLen → Bool) : List (List Bool) → PMF (List Bool) :=
  fun xs => PMF.pure (PRF.funWord (R (K xs)))

/-- The cache of a table. -/
def cacheV (st : VTab) : RandomOracle.Cache (fun _ : D => Fin p.outLen → Bool) :=
  fun d => (st.find? fun e => decide (K e.1 = d)).map fun e => PRF.wordFun p.outLen e.2

/-- The law of the values. -/
noncomputable def distV : (d : D) → PMF (Fin p.outLen → Bool) :=
  fun _ => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool)

theorem answer_stepG {γ : Type} (c : RandomOracle.Cache (fun _ : D => Fin p.outLen → Bool))
    (d : D) (hc : c d = none) (g : (Fin p.outLen → Bool) → (D → Fin p.outLen → Bool) → γ) :
    ((Probability.PMF.uniformOfFintype (Fin p.outLen → Bool)).bind fun v =>
      (RandomOracle.complete (distV p) (Function.update c d (some v))).map (g v)) =
      (RandomOracle.complete (distV p) c).map fun R => g (R d) R := by
  have hac := RandomOracle.answer_complete (distV (D := D) p) c d
  rw [RandomOracle.answer_of_none _ _ _ hc] at hac
  have h2 := congrArg (PMF.map fun z : (Fin p.outLen → Bool) × (D → Fin p.outLen → Bool) =>
    g z.1 z.2) hac
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp] at h2
  rw [show (fun z : (Fin p.outLen → Bool) × (D → Fin p.outLen → Bool) => g z.1 z.2) ∘
    (fun table => (table d, table)) = fun R => g (R d) R from rfl] at h2
  refine Eq.trans ?_ h2
  simp only [distV]
  congr 1
  funext val
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

theorem find_append_some {st : VTab} {P : List (List Bool) × List Bool → Bool}
    {e : List (List Bool) × List Bool} (h : st.find? P = some e) (x) :
    (st ++ [x]).find? P = some e := by
  rw [List.find?_append, h]; rfl

theorem find_append_none {st : VTab} {P : List (List Bool) × List Bool → Bool}
    (h : st.find? P = none) (x) : (st ++ [x]).find? P = if P x then some x else none := by
  rw [List.find?_append, h]
  simp only [Option.none_or]
  by_cases hx : P x <;> simp [List.find?, hx]

/-- The eager challenger with the function in its state. -/
noncomputable def eagerKO : Fin 1 × List Bool → StateT (VTab × (D → Fin p.outLen → Bool)) PMF
    (List Bool) :=
  fun q s => (VarPRF.vlOracle p (eagerK p K s.2) q s.1).map fun y => (y.1, (y.2, s.2))

/-- The completion of the cache, paired with the table. -/
noncomputable def relV (st : VTab) : PMF (VTab × (D → Fin p.outLen → Bool)) :=
  (RandomOracle.complete (distV p) (cacheV p K st)).map fun R => (st, R)

/-- **Lazy sampling for `f ∘ K`.** -/
theorem colO_eq_eager (A : Machine 1) (w0 : List Bool) :
    (A.runWith (colO p K) w0 []).map Prod.fst =
      (Probability.PMF.uniformOfFintype (D → Fin p.outLen → Bool)).bind fun R =>
        (A.runWith (VarPRF.vlOracle p (eagerK p K R)) w0 []).map Prod.fst := by
  let Inv : VTab → Prop := fun st => ∀ e ∈ st, e.2.length = p.outLen
  have hpres : ∀ q st, Inv st → ∀ a st', (a, st') ∈ (colO p K q st).support → Inv st' := by
    intro q st hst a st' hm
    unfold colO at hm
    split at hm
    · split_ifs at hm
      · split at hm
        · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hst
        · split at hm
          · rename_i e he
            rw [PMF.mem_support_pure_iff] at hm
            rw [(Prod.mk.inj hm).2]
            intro e' he'
            rcases List.mem_append.mp he' with h | h
            · exact hst e' h
            · rw [List.mem_singleton.mp h]; exact hst e (List.mem_of_find?_eq_some he)
          · obtain ⟨y, hy, hy'⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
            rw [← (Prod.mk.inj hy').2]
            intro e' he'
            rcases List.mem_append.mp he' with h | h
            · exact hst e' h
            · rw [List.mem_singleton.mp h]; exact BitString.length_of_mem_support_uniformList hy
      · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hst
    · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hst
  have hstep : ∀ q st, Inv st →
      (colO p K q st).bind (fun (a, s') => (relV p K s').map (a, ·)) =
        (relV p K st).bind (eagerKO p K q) := by
    rintro ⟨o, w⟩ st hst
    unfold relV
    rw [PMF.bind_map]
    simp only [Function.comp_def, eagerKO]
    unfold colO VarPRF.vlOracle
    simp only
    cases hd : decodeBy PrefixFreePRF.tupleEmb w with
    | none =>
      simp only [PMF.pure_bind, PMF.pure_map, PMF.map_comp]
      rw [← PMF.bind_pure_comp]; rfl
    | some xs =>
      simp only
      by_cases hx : PrefixFreePRF.IsInput p xs
      · simp only [if_pos hx]
        cases hf : st.find? (fun e => decide (e.1 = xs)) with
        | some e =>
          simp only [PMF.pure_bind, PMF.pure_map, PMF.map_comp]
          rw [← PMF.bind_pure_comp]; rfl
        | none =>
          simp only [eagerK, PMF.pure_map]
          cases hk : st.find? (fun e => decide (K e.1 = K xs)) with
          | some e =>
            have hcache : cacheV p K (st ++ [(xs, e.2)]) = cacheV p K st := by
              funext d
              unfold cacheV
              cases hd' : st.find? (fun e' => decide (K e'.1 = d)) with
              | some e' => rw [find_append_some hd']
              | none =>
                rw [find_append_none hd']
                have : K xs ≠ d := by
                  intro h'
                  rw [← h'] at hd'
                  rw [hd'] at hk
                  simp at hk
                simp [this]
            have hc : cacheV p K st (K xs) = some (PRF.wordFun p.outLen e.2) := by
              simp [cacheV, hk]
            have hlen : e.2.length = p.outLen := hst e (List.mem_of_find?_eq_some hk)
            simp only [PMF.pure_bind, hcache, PMF.map_comp]
            rw [← PMF.bind_pure_comp]
            apply Probability.PMF.bind_congr_on_support
            intro R hR
            rw [RandomOracle.complete_agrees (distV p) _ R hR (K xs) _ hc]
            have : PRF.funWord (PRF.wordFun p.outLen e.2) = e.2 := by
              rw [← hlen]; exact PRF.funWord_wordFun e.2
            simp only [Function.comp_apply, this]
          | none =>
            have hc : cacheV p K st (K xs) = none := by simp [cacheV, hk]
            have hcache : ∀ v : Fin p.outLen → Bool,
                cacheV p K (st ++ [(xs, PRF.funWord v)]) =
                  Function.update (cacheV p K st) (K xs) (some v) := by
              intro v
              funext d
              by_cases hdx : d = K xs
              · subst hdx
                simp [cacheV, find_append_none hk, PRF.wordFun_funWord]
              · rw [Function.update_of_ne hdx]
                unfold cacheV
                cases hd' : st.find? (fun e' => decide (K e'.1 = d)) with
                | some e' => rw [find_append_some hd']
                | none =>
                  rw [find_append_none hd']
                  simp [Ne.symm hdx]
            have hac := answer_stepG p (cacheV p K st) (K xs) hc
              (fun v R => (PRF.funWord v, (st ++ [(xs, PRF.funWord v)], R)))
            rw [show uniformWord p.outLen = (Probability.PMF.uniformOfFintype
              (Fin p.outLen → Bool)).map PRF.funWord from rfl, PMF.map_comp, PMF.bind_map]
            simp only [Function.comp_def, hcache, PMF.map_comp]
            rw [hac, ← PMF.bind_pure_comp]
            refine congrArg (PMF.bind _) ?_
            funext R
            simp only [Function.comp_apply, PMF.pure_map]
      · simp only [if_neg hx, PMF.pure_bind, PMF.pure_map, PMF.map_comp]
        rw [← PMF.bind_pure_comp]; rfl
  have hsim := GGM.runWith_simulation_of_invariant (colO p K) (eagerKO p K) (relV p K) Inv
    hpres hstep (A.machine.runOracle A.time w0) [] (by intro e he; simp at he)
  have h1 := congrArg (PMF.map Prod.fst) hsim
  rw [GGM.map_fst_bind_relate] at h1
  rw [Machine.runWith, h1]
  have hrel : RandomOracle.complete (distV p) (cacheV p K []) =
      Probability.PMF.uniformOfFintype (D → Fin p.outLen → Bool) := by
    have : cacheV p K [] = fun _ => none := by funext d; rfl
    rw [this, RandomOracle.complete_empty]
    exact Probability.PMF.pi_uniformOfFintype
  unfold relV
  rw [hrel, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) ?_
  funext R
  simp only [Function.comp_apply]
  have hms := ProbOracleComp.runWith_map_state_of_invariant (eagerKO p K)
    (VarPRF.vlOracle p (eagerK p K R)) Prod.fst (fun s => s.2 = R)
    (by
      rintro q ⟨st, R'⟩ hs a ⟨st', R''⟩ hm
      unfold eagerKO at hm
      obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      simp only [Prod.mk.injEq] at hy
      simp only at hs ⊢
      rw [← hy.2.2, hs])
    (by
      rintro q ⟨st, R'⟩ hs
      simp only at hs
      subst hs
      unfold eagerKO
      rw [PMF.map_comp]
      exact PMF.map_id _)
    (A.machine.runOracle A.time w0) ([], R) rfl
  rw [Machine.runWith, ← hms, PMF.map_comp]
  rfl

/-! ### Identical until a collision -/

/-- The bad event: two recorded inputs with the same image under `K`. -/
def Coll (st : VTab) : Prop := ¬ (st.map fun e => K e.1).Nodup

theorem coll_append {st : VTab} (h : Coll K st) (x) : Coll K (st ++ [x]) := by
  unfold Coll at h ⊢
  rw [List.map_append]
  exact fun hn => h (List.Nodup.sublist (List.sublist_append_left _ _) hn)

theorem coll_of_find {st : VTab} {xs : List (List Bool)} {e} (h : st.find? (fun e =>
    decide (K e.1 = K xs)) = some e) (y : List Bool) : Coll K (st ++ [(xs, y)]) := by
  unfold Coll
  rw [List.map_append, List.nodup_append]
  rintro ⟨-, -, hd⟩
  have he := List.mem_of_find?_eq_some h
  have hk := List.find?_some h
  simp only [decide_eq_true_eq] at hk
  exact hd _ (List.mem_map.mpr ⟨e, he, rfl⟩) _ (List.mem_singleton_self _) hk

/-- **`colO` and fresh answers are identical until a collision.** -/
theorem colO_untilBad :
    ProbOracleComp.IdenticalUntilBad (colO p K)
      (VarPRF.vlOracle p (fun _ => uniformWord p.outLen)) (Coll K) := by
  refine OracleComp.IdenticalUntilBad.probOracleComp ⟨?_, ?_, ?_⟩
  · rintro ⟨o, w⟩ st hs a st' hs'
    unfold colO VarPRF.vlOracle
    simp only
    cases hd : decodeBy PrefixFreePRF.tupleEmb w with
    | none => rfl
    | some xs =>
      simp only
      split_ifs with hx
      · cases hf : st.find? (fun e => decide (e.1 = xs)) with
        | some e => rfl
        | none =>
          simp only
          cases hk : st.find? (fun e => decide (K e.1 = K xs)) with
          | none => rfl
          | some e =>
            simp only
            have z : ∀ μ : PMF (List Bool × VTab), (∀ y ∈ μ.support, Coll K y.2) →
                μ (a, st') = 0 :=
              fun μ hμ => (PMF.apply_eq_zero_iff _ _).mpr fun hm => hs' (hμ _ hm)
            rw [z, z]
            · intro y hy
              obtain ⟨y', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
              exact coll_of_find K hk _
            · intro y hy
              rw [PMF.mem_support_pure_iff] at hy
              rw [hy]
              exact coll_of_find K hk _
      · rfl
  · rintro q st hs ⟨a, st'⟩ hm
    unfold colO at hm
    split at hm
    · split_ifs at hm
      · split at hm
        · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hs
        · split at hm
          · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact coll_append K hs _
          · obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
            rw [← (Prod.mk.inj hy).2]; exact coll_append K hs _
      · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hs
    · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hs
  · rintro q st hs ⟨a, st'⟩ hm
    unfold VarPRF.vlOracle at hm
    split at hm
    · split_ifs at hm
      · split at hm
        · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hs
        · obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          rw [← (Prod.mk.inj hy).2]; exact coll_append K hs _
      · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hs
    · rw [PMF.mem_support_pure_iff] at hm; rw [(Prod.mk.inj hm).2]; exact hs

/-- **The difference lemma**: the probabilities of output `1` against `colO` and against fresh
answers differ by at most the probability of a collision in the run with fresh answers. -/
theorem colO_abs_sub_le (A : Machine 1) (w0 : List Bool) :
    |(((A.runWith (colO p K) w0 []).map Prod.fst) [true]).toReal -
        (((A.runWith (VarPRF.vlOracle p (fun _ => uniformWord p.outLen)) w0 []).map Prod.fst)
          [true]).toReal| ≤
      ((A.runWith (VarPRF.vlOracle p (fun _ => uniformWord p.outLen)) w0 []).toOuterMeasure
        {x | Coll K x.2}).toReal := by
  have h := (colO_untilBad p K).symm.abs_sub_le (A.machine.runOracle A.time w0) []
    (fun x => PMF.pure x.1) [true]
  rw [abs_sub_comm] at h
  rw [Machine.runWith, Machine.runWith, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact h

end Collide

end Foundations.NMAC
