import Definitions.Def_Foundations_Cascade_Node
import CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# The cascade (Theorem 6.4): deferred sampling and the query bound for node challengers

Boneh–Shoup (v0.6), proof of Theorem 6.4 (p. 229, via the proof of Theorem 4.11). Generic steps
for the node challengers of `Def_Foundations_Cascade_Node`:

* `nodeOut_defer` (**deferred sampling**): `D.bind (r ↦ nodeOut … (selAt base i (pure r)))` is
  `nodeOut … (selAt base i D)`: drawing the value of the `i`-th new node before the run is drawing
  it when the node appears. This is how the PRF adversary `B` of the proof plants its challenge
  function at the `i`-th node.
* `nodeOut_agree` (**the query bound**): value laws that agree below `N ≥ A.time` give the same
  output law, because the table never has more nodes than `A` has made queries
  (`nodeOut_final_len`, from cslib-frontier's `query_bounds_runOracle`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo Cslib
open scoped ENNReal

/-! ### Deferred sampling -/

section Defer

variable {β : Type} (kappa m t : ℕ) (base : ℕ → PMF β) (i : ℕ)
  (ans : β → List (List Bool) → List Bool)

/-- The value laws with the law `D` at position `i`. -/
noncomputable def selAt (D : PMF β) : ℕ → PMF β := fun c => if c = i then D else base c

/-- The node sampler carrying the value of position `i` in its state. -/
noncomputable def carryI : List (List Bool) → NTab β × β → PMF (List Bool × (NTab β × β)) :=
  fun xs s => (nodeI kappa m t (selAt base i (PMF.pure s.2)) ans xs s.1).map
    fun y => (y.1, (y.2, s.2))

/-- Before position `i` is filled, its value is still to be drawn from `D`. -/
noncomputable def relD (D : PMF β) (T : NTab β) : PMF (NTab β × β) :=
  if h : i < T.length then PMF.pure (T, (T[i]).2) else D.map fun r => (T, r)

theorem relD_fst (D : PMF β) (T : NTab β) : ∀ s ∈ (relD i D T).support, s.1 = T := by
  intro s hs
  unfold relD at hs
  split_ifs at hs
  · rw [PMF.mem_support_pure_iff] at hs; rw [hs]
  · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs; rfl

theorem defer_step (D : PMF β) (xs : List (List Bool)) (T : NTab β) :
    (nodeI kappa m t (selAt base i D) ans xs T).bind (fun z => (relD i D z.2).map (z.1, ·)) =
      (relD i D T).bind (carryI kappa m t base i ans xs) := by
  have hcarry : ∀ s ∈ (relD i D T).support, carryI kappa m t base i ans xs s =
      (nodeI kappa m t (selAt base i (PMF.pure s.2)) ans xs T).map fun y => (y.1, (y.2, s.2)) := by
    intro s hs
    rw [carryI, relD_fst i D T s hs]
  rw [Probability.PMF.bind_congr_on_support _ _ _ hcarry]
  unfold nodeI
  by_cases hl : xs.length < t
  · simp only [if_pos hl, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [← Probability.PMF.bind_congr_on_support (relD i D T)
      (fun s => (uniformWord kappa).map fun y => (y, s)) _ (fun s hs => by
        have := relD_fst i D T s hs
        rcases s with ⟨s1, s2⟩
        simp only at this
        subst this
        rfl)]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  · simp only [if_neg hl]
    cases hlk : lookN T (xs.take m) with
    | some v =>
      simp only [PMF.pure_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨s1, s2⟩ hs
      have := relD_fst i D T _ hs
      simp only at this
      subst this
      rfl
    | none =>
      simp only [PMF.bind_map, PMF.map_comp]
      set u := xs.take m
      rcases lt_trichotomy T.length i with hlt | heq | hgt
      · have hrel : ∀ v, relD i D (T ++ [(u, v)]) = D.map fun r => (T ++ [(u, v)], r) := by
          intro v; unfold relD; rw [dif_neg (by simp; omega)]
        have hsel : ∀ r : PMF β, selAt base i r T.length = base T.length := by
          intro r; unfold selAt; rw [if_neg (by omega)]
        simp only [Function.comp_def, hrel, hsel, PMF.map_comp]
        unfold relD
        rw [dif_neg (by omega), PMF.bind_map]
        simp only [Function.comp_def, hsel]
        simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _
      · have hrel : ∀ v, relD i D (T ++ [(u, v)]) = PMF.pure (T ++ [(u, v)], v) := by
          intro v
          unfold relD
          rw [dif_pos (by simp; omega)]
          congr
          simp [← heq]
        have hsel : ∀ r : PMF β, selAt base i r T.length = r := by
          intro r; unfold selAt; rw [if_pos heq]
        simp only [Function.comp_def, hrel, hsel, PMF.pure_map]
        unfold relD
        rw [dif_neg (by omega), PMF.bind_map]
        simp only [Function.comp_def, hsel, PMF.pure_map]
      · have hrel : ∀ v, relD i D (T ++ [(u, v)]) = PMF.pure (T ++ [(u, v)], (T[i]'hgt).2) := by
          intro v
          unfold relD
          rw [dif_pos (by simp; omega)]
          congr 2
          rw [List.getElem_append_left]
        have hsel : ∀ r : PMF β, selAt base i r T.length = base T.length := by
          intro r; unfold selAt; rw [if_neg (by omega)]
        simp only [Function.comp_def, hrel, hsel, PMF.pure_map]
        unfold relD
        rw [dif_pos hgt, PMF.pure_bind]
        simp only [hsel, PMF.map_comp, Function.comp_def]
        rw [← PMF.bind_pure_comp]
        rfl

/-- **Deferred sampling.** -/
theorem nodeOut_defer (p : PrefixFreePRF.Params) (D : PMF β) (A : Machine 1) :
    D.bind (fun r => nodeOut p m t (selAt base i (PMF.pure r)) ans A) =
      nodeOut p m t (selAt base i D) ans A := by
  have h1 := pfW_sim p (nodeI p.outLen m t (selAt base i D) ans) (carryI p.outLen m t base i ans)
    (relD i D) (fun _ => True) (by intros; trivial)
    (fun st T xs _ _ _ => defer_step p.outLen m t base i ans D xs T) A
    (PrefixFreePRF.paramsWord p) [] [] trivial
  have h2 : ∀ r : β, (A.runWith (pfW p (carryI p.outLen m t base i ans))
      (PrefixFreePRF.paramsWord p) ([], ([], r))).map Prod.fst =
        nodeOut p m t (selAt base i (PMF.pure r)) ans A := by
    intro r
    have h := pfW_sim p (carryI p.outLen m t base i ans)
      (nodeI p.outLen m t (selAt base i (PMF.pure r)) ans) (fun s => PMF.pure s.1)
      (fun x => x.2.2 = r)
      (by
        intro st s xs hs _ _ z hz
        unfold carryI at hz
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        exact hs)
      (by
        rintro st ⟨T, r'⟩ xs hs _ _
        simp only at hs
        subst hs
        unfold carryI
        simp only [PMF.pure_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
        exact PMF.bind_pure _)
      A (PrefixFreePRF.paramsWord p) [] ([], r) rfl
    rw [h, PMF.pure_bind]
    rfl
  unfold nodeOut at h1 ⊢
  rw [h1]
  unfold relD
  rw [dif_neg (by simp), PMF.bind_map]
  congr 1
  funext r
  rw [Function.comp_apply]
  exact (h2 r).symm

end Defer

/-! ### The query bound -/

section QueryBound

variable {β : Type} (p : PrefixFreePRF.Params) (m t : ℕ)
  (ans : β → List (List Bool) → List Bool)

theorem nodeO_len (sel : ℕ → PMF β) (q : Fin 1 × List Bool) (s : PfTab × NTab β)
    (y : List Bool × (PfTab × NTab β)) (hy : y ∈ (pfW p (nodeI p.outLen m t sel ans) q s).support) :
    y.2.2 = s.2 ∨ ∃ e, y.2.2 = s.2 ++ [e] := by
  rcases pfW_support p _ q s y hy with h | ⟨xs, -, -, z, hz, rfl⟩
  · exact Or.inl (by rw [h])
  · rcases nodeI_support _ m t sel ans xs s.2 z hz with h | ⟨-, -, v, -, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, rfl⟩

/-- **The node table never has more entries than `A`'s clock.** -/
theorem nodeOut_final_len (sel : ℕ → PMF β) (A : Machine 1) (w0 : List Bool) :
    ∀ x ∈ (A.runWith (pfW p (nodeI p.outLen m t sel ans)) w0 ([], [])).support,
      x.2.2.length ≤ A.time := by
  intro x hx
  rw [Machine.runWith, ← ProbOracleComp.run_interpret_withTranscript _ _ ([], []) []] at hx
  obtain ⟨⟨r, S, tr⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hinv := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript (pfW p (nodeI p.outLen m t sel ans)))
    (fun st => st.1.2.length ≤ st.2.length) (by
      rintro q ⟨S₀, tr₀⟩ hS₀ a ⟨S₁, tr₁⟩ hmem
      simp only [OracleComp.withTranscript] at hmem
      obtain ⟨⟨a', S'⟩, hS', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl, rfl⟩ := heq
      simp only [List.length_cons]
      simp only at hS₀
      rcases nodeO_len p m t ans sel q S₀ _ hS' with h | ⟨e, h⟩
      · simp only at h; rw [h]; omega
      · simp only at h; rw [h, List.length_append]; simp; omega)
    (A.machine.runOracle A.time w0) (([], []), []) (by simp) r (S, tr) hy
  have hq := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w0).1
  have htr := hq.length_transcript_le (pfW p (nodeI p.outLen m t sel ans)) hy
  simp only at hinv ⊢
  omega

theorem pfW_apply_congr {σ : Type} (inner inner' : List (List Bool) → σ → PMF (List Bool × σ))
    (q : Fin 1 × List Bool) (s : PfTab × σ) (P : σ → Prop)
    (h : ∀ xs z, P z.2 → inner xs s.2 z = inner' xs s.2 z)
    (y : List Bool × (PfTab × σ)) (hy : P y.2.2) :
    pfW p inner q s y = pfW p inner' q s y := by
  unfold pfW
  split
  · split_ifs
    · split
      · rfl
      · rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z => ?_
        split_ifs with hz
        · rw [h _ z (by rw [hz] at hy; exact hy)]
        · rfl
    · rfl
  · rfl

/-- **The query bound.** -/
theorem nodeOut_agree (sel sel' : ℕ → PMF β) (N : ℕ) (hsel : ∀ c < N, sel c = sel' c)
    (A : Machine 1) (hN : A.time ≤ N) :
    nodeOut p m t sel ans A = nodeOut p m t sel' ans A := by
  let G : PfTab × NTab β → Prop := fun s => s.2.length ≤ N
  have hbad : ∀ s : ℕ → PMF β, ∀ q x, ¬ G x →
      ∀ y ∈ (pfW p (nodeI p.outLen m t s ans) q x).support, ¬ G y.2 := by
    intro s q x hx y hy
    rcases nodeO_len p m t ans s q x y hy with h | ⟨e, h⟩
    · simp only [G] at hx ⊢; rw [h]; exact hx
    · simp only [G] at hx ⊢; rw [h, List.length_append]; omega
  have hag : ∀ q x, G x → ∀ y, G y.2 →
      pfW p (nodeI p.outLen m t sel ans) q x y = pfW p (nodeI p.outLen m t sel' ans) q x y := by
    intro q x hx y hy
    apply pfW_apply_congr p _ _ q x (fun T => T.length ≤ N) _ y hy
    intro xs z hz
    by_cases hlt : x.2.length < N
    · unfold nodeI; rw [hsel _ hlt]
    · unfold nodeI
      split_ifs
      · rfl
      · split
        · rfl
        · rw [PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun v => ?_
          split_ifs with hv
          · exfalso; rw [hv] at hz; simp at hz; simp only [G] at hx; omega
          · rfl
  have hrun := PRFMAC.runWith_agree (pfW p (nodeI p.outLen m t sel ans))
    (pfW p (nodeI p.outLen m t sel' ans)) G (hbad sel) (hbad sel') hag
    (A.machine.runOracle A.time (PrefixFreePRF.paramsWord p)) ([], [])
  have heq : A.runWith (pfW p (nodeI p.outLen m t sel ans)) (PrefixFreePRF.paramsWord p) ([], []) =
      A.runWith (pfW p (nodeI p.outLen m t sel' ans)) (PrefixFreePRF.paramsWord p) ([], []) := by
    ext x
    by_cases hx : G x.2
    · exact hrun x hx
    · have h1 : A.runWith (pfW p (nodeI p.outLen m t sel ans)) (PrefixFreePRF.paramsWord p)
          ([], []) x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
          hx ((nodeOut_final_len p m t ans sel A _ x hm).trans hN)
      have h2 : A.runWith (pfW p (nodeI p.outLen m t sel' ans)) (PrefixFreePRF.paramsWord p)
          ([], []) x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
          hx ((nodeOut_final_len p m t ans sel' A _ x hm).trans hN)
      rw [h1, h2]
  unfold nodeOut
  rw [heq]

end QueryBound

end Foundations.Cascade
