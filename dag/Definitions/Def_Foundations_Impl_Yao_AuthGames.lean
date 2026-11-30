import Definitions.Def_Foundations_Impl_Yao_Bits

/-!
# Yao's garbled circuits: the games of the authenticity proof

Tools for the authenticity proof of the standard-model `Garble0` (`Def_Foundations_Impl_Yao`;
Boneh–Shoup Section 23.3.5, Attack Game 23.2 / Definition 23.3).

## One-shot challengers with a secret state

The challenger of Attack Game 23.2 answers the first well-formed query `(f, x)` (`authQuery`) from
a law and keeps a secret (`(F, X, d)`), which the experiment reads after the adversary has
finished. `oneShotS p ans` is this challenger with the answer law `ans f x : PMF (answer × secret)`;
`runS p A ans` the joint law of the adversary's output and the final state. Generic facts:

* `runS_mapState`: mapping the secrets of the answer laws maps the final state;
* `runS_congr`: only the answer laws of well-formed queries matter;
* `defer_runS`: a secret drawn up front can be drawn inside the single answer;
* `runS_guess`: if the answer `V f x ω` does not depend on a coordinate `get f x ω` of the
  uniform randomness `ω`, the adversary predicts it (`P f x Ŷ (get f x ω)`) with probability at
  most `max_Ŷ Pr_y[P f x Ŷ y]`; `unif_guess` is the version for randomness drawn up front.

## Forgeries reveal an inactive key

`forge_of_win`: in the real game, a forgery `Ŷ ≠ Eval(F, X)` that `Decode` accepts contains, at
some output position `t`, a token whose key is the key of the *inactive* token of the output wire
`o_t` (the token of the value `o_t` does not carry on `x`): `Forge`. `authExp_le`: the winning
probability of Attack Game 23.2 is at most the probability of `Forge` against the challenger
answering from hybrid `0` (`ansH … 0`), which keeps its whole randomness.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-! ### One-shot challengers with a secret state -/

open Classical in
/-- The well-formed queries of Attack Game 23.2: `(f, x)` with a circuit `f` and an input `x`. -/
noncomputable def authQuery (p : Params) (w : List Bool) : Option (Circuit × List Bool) :=
  match decodeArgs 2 w with
  | some [wf, x] =>
    match decodeBy encCircuit wf with
    | some f => if IsCircuit p f ∧ IsInput p x then some (f, x) else none
    | none => none
  | _ => none

theorem authQuery_valid {p : Params} {w : List Bool} {f : Circuit} {x : List Bool}
    (h : authQuery p w = some (f, x)) : IsCircuit p f ∧ IsInput p x := by
  unfold authQuery at h
  split at h
  · split at h
    · split_ifs at h with hv
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hv
    · cases h
  · cases h

/-- The one-shot challenger answering the first well-formed query `(f, x)` from the law
`ans f x` of (answer, secret); the state keeps the secret. -/
noncomputable def oneShotS (p : Params) {S : Type} (ans : Circuit → List Bool → PMF (List Bool × S)) :
    Fin 1 × List Bool → StateT (Option S) PMF (List Bool) := fun q s =>
  match s with
  | some _ => PMF.pure ([], s)
  | none =>
    match authQuery p q.2 with
    | some fx => (ans fx.1 fx.2).map fun c => (c.1, some c.2)
    | none => PMF.pure ([], none)

/-- The run of `A` against `oneShotS p ans`. -/
noncomputable def runS (p : Params) {S : Type} (A : Machine 1)
    (ans : Circuit → List Bool → PMF (List Bool × S)) : PMF (List Bool × Option S) :=
  A.runWith (oneShotS p ans) (paramsWord p) none

/-- Oracles related by a map of states run alike, the state mapped. -/
theorem runWith_mapState {Q σ₁ σ₂ α : Type} (O₁ : Q → StateT σ₁ PMF (List Bool))
    (O₂ : Q → StateT σ₂ PMF (List Bool)) (g : σ₁ → σ₂)
    (h : ∀ q s, O₂ q (g s) = (O₁ q s).map fun r => (r.1, g r.2))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, ProbOracleComp.runWith O₂ P (g s) =
      (ProbOracleComp.runWith O₁ P s).map fun r => (r.1, g r.2) := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s; simp
  | sample_bind n cont ih =>
    intro s
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun i => ih i s)
  | query_bind q cont ih =>
    intro s
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rw [h, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- **Mapping the secrets.** -/
theorem runS_mapState {S S' : Type} (p : Params) (A : Machine 1)
    (ans : Circuit → List Bool → PMF (List Bool × S))
    (ans' : Circuit → List Bool → PMF (List Bool × S')) (ψ : S → S')
    (h : ∀ f x, IsCircuit p f → IsInput p x → (ans f x).map (fun c => (c.1, ψ c.2)) = ans' f x) :
    (runS p A ans).map (fun r => (r.1, r.2.map ψ)) = runS p A ans' := by
  unfold runS Machine.runWith
  refine (runWith_mapState (oneShotS p ans) (oneShotS p ans') (Option.map ψ) ?_
    (A.machine.runOracle A.time (paramsWord p)) none).symm
  intro q s
  cases s with
  | some s => simp [oneShotS]
  | none =>
    simp only [oneShotS, Option.map_none]
    rcases hq : authQuery p q.2 with _ | ⟨f, x⟩
    · simp
    · obtain ⟨hf, hx⟩ := authQuery_valid hq
      simp only
      rw [← h f x hf hx, PMF.map_comp, PMF.map_comp]
      rfl

/-- **Only the well-formed queries matter.** -/
theorem runS_congr {S : Type} (p : Params) (A : Machine 1)
    (ans ans' : Circuit → List Bool → PMF (List Bool × S))
    (h : ∀ f x, IsCircuit p f → IsInput p x → ans f x = ans' f x) :
    runS p A ans = runS p A ans' := by
  have := runS_mapState p A ans ans' id (fun f x hf hx => by
    rw [← h f x hf hx]
    exact PMF.map_id _)
  rw [← this]
  have e : (fun r : List Bool × Option S => (r.1, Option.map id r.2)) = id := by funext r; simp
  rw [e, PMF.map_id]

/-- From a state `some s` the one-shot challengers only answer `[]`. -/
theorem runWith_oneShotS_done {S α : Type} (p : Params)
    (ans ans' : Circuit → List Bool → PMF (List Bool × S))
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) (s : S) :
    ProbOracleComp.runWith (oneShotS p ans) P (some s) =
      ProbOracleComp.runWith (oneShotS p ans') P (some s) := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query]
    show (oneShotS p ans q (some s)).bind _ = (oneShotS p ans' q (some s)).bind _
    simp only [oneShotS, PMF.pure_bind]
    exact ih []

theorem defer_runWith {Θ S α : Type} (p : Params) (μ : PMF Θ)
    (ans : Θ → Circuit → List Bool → PMF (List Bool × S))
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    μ.bind (fun θ => ProbOracleComp.runWith (oneShotS p (ans θ)) P none) =
      ProbOracleComp.runWith (oneShotS p (fun f x => μ.bind fun θ => ans θ f x)) P none := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hq : authQuery p q.2 with _ | ⟨f, x⟩
    · have e : ∀ an : Circuit → List Bool → PMF (List Bool × S), (oneShotS p an q none).bind
          (fun y => ProbOracleComp.runWith (oneShotS p an) (cont y.1) y.2) =
          ProbOracleComp.runWith (oneShotS p an) (cont []) none := by
        intro an
        show (oneShotS p an q none).bind _ = _
        simp only [oneShotS, hq, PMF.pure_bind]
      simp only [e]
      exact ih []
    · let A0 : Circuit → List Bool → PMF (List Bool × S) := fun f x => μ.bind fun θ => ans θ f x
      let G : List Bool × S → PMF (α × Option S) := fun c =>
        ProbOracleComp.runWith (oneShotS p A0) (cont c.1) (some c.2)
      have e : ∀ an : Circuit → List Bool → PMF (List Bool × S), (oneShotS p an q none).bind
          (fun y => ProbOracleComp.runWith (oneShotS p an) (cont y.1) y.2) = (an f x).bind G := by
        intro an
        show (oneShotS p an q none).bind _ = _
        simp only [oneShotS, hq, PMF.bind_map]
        congr 1
        funext c
        exact runWith_oneShotS_done p an A0 (cont c.1) c.2
      simp only [e]
      rw [← PMF.bind_bind]

/-- **Deferring a secret drawn up front into the single answer.** -/
theorem defer_runS {Θ S : Type} (p : Params) (A : Machine 1) (μ : PMF Θ)
    (ans : Θ → Circuit → List Bool → PMF (List Bool × S)) :
    μ.bind (fun θ => runS p A (ans θ)) = runS p A (fun f x => μ.bind fun θ => ans θ f x) :=
  defer_runWith p μ ans _

/-! ### Guessing an unused coordinate -/

theorem toOuterMeasure_bind_le {α β : Type} (μ : PMF α) (g : α → PMF β) (s : Set β)
    (ε : ENNReal) (h : ∀ a, (g a).toOuterMeasure s ≤ ε) : (μ.bind g).toOuterMeasure s ≤ ε := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (g a).toOuterMeasure s ≤ ∑' a, μ a * ε :=
        ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Guessing an unused coordinate of up-front randomness.** -/
theorem unif_guess {Ω X β : Type} [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]
    (get : Ω → X) (set : Ω → X → Ω) (h1 : ∀ ω x, get (set ω x) = x) (h2 : ∀ ω, set ω (get ω) = ω)
    (h3 : ∀ ω x y, set (set ω x) y = set ω y) (H : Ω → PMF β) (hH : ∀ ω y, H (set ω y) = H ω)
    (P : β → X → Prop) (ε : ENNReal) (hP : ∀ b, (unif X).toOuterMeasure {y | P b y} ≤ ε) :
    ((unif Ω).bind fun ω => (H ω).map fun b => (b, get ω)).toOuterMeasure {r | P r.1 r.2} ≤ ε := by
  have hr := unif_resample get set h1 h2 h3 (fun ω y => (H ω).map fun b => (b, y))
    (fun ω x y => by simp only [hH])
  have e : ((unif Ω).bind fun ω => (H ω).map fun b => (b, get ω)) =
      (unif X).bind fun y => (unif Ω).bind fun ω => (H ω).map fun b => (b, y) := by
    have e1 : ((unif Ω).bind fun ω => (H ω).map fun b => (b, get ω)) =
        ((unif Ω).map fun ω => (H ω).map fun b => (b, get ω)).bind id := by
      rw [PMF.bind_map]; rfl
    rw [e1, ← hr, PMF.bind_bind]
    congr 1
    funext y
    rw [PMF.bind_map]
    rfl
  rw [e, PMF.bind_comm]
  apply toOuterMeasure_bind_le
  intro ω
  have e2 : ((unif X).bind fun y => (H ω).map fun b => (b, y)) =
      (H ω).bind fun b => (unif X).map fun y => (b, y) := by
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  rw [e2]
  apply toOuterMeasure_bind_le
  intro b
  rw [PMF.toOuterMeasure_map_apply]
  exact hP b

/-- **Guessing an unused coordinate of randomness drawn in the single answer.** If the answer
`V f x ω` to `(f, x)` does not depend on the coordinate `get f x ω` of `ω` (a lens `get`/`set`),
the final output `Ŷ` satisfies `P f x Ŷ (get f x ω)` with probability at most `ε`, a bound for
`Pr_y[P f x Ŷ y]` for every `f, x, Ŷ`. -/
theorem runS_guess {Ω X : Type} [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] (p : Params)
    (A : Machine 1) (get : Circuit → List Bool → Ω → X) (set : Circuit → List Bool → Ω → X → Ω)
    (h1 : ∀ f x ω y, get f x (set f x ω y) = y) (h2 : ∀ f x ω, set f x ω (get f x ω) = ω)
    (h3 : ∀ f x ω y y', set f x (set f x ω y) y' = set f x ω y')
    (V : Circuit → List Bool → Ω → List Bool)
    (hV : ∀ f x ω y, IsCircuit p f → IsInput p x → V f x (set f x ω y) = V f x ω)
    (P : Circuit → List Bool → List Bool → X → Prop) (ε : ENNReal)
    (hP : ∀ f x Y, (unif X).toOuterMeasure {y | P f x Y y} ≤ ε) :
    (runS p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x, ω)))).toOuterMeasure
      {r | ∃ f x ω, r.2 = some (f, x, ω) ∧ P f x r.1 (get f x ω)} ≤ ε := by
  have e1 := runS_mapState p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x, ω)))
    (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x, get f x ω)))
    (fun s => (s.1, s.2.1, get s.1 s.2.1 s.2.2)) (fun f x _ _ => by rw [PMF.map_comp]; rfl)
  have hset : {r : List Bool × Option (Circuit × List Bool × Ω) |
      ∃ f x ω, r.2 = some (f, x, ω) ∧ P f x r.1 (get f x ω)} =
      (fun r => (r.1, r.2.map fun s => (s.1, s.2.1, get s.1 s.2.1 s.2.2))) ⁻¹'
        {r | ∃ f x y, r.2 = some (f, x, y) ∧ P f x r.1 y} := by
    ext ⟨Y, s⟩
    rcases s with _ | ⟨f, x, ω⟩ <;> simp
  rw [hset, ← PMF.toOuterMeasure_map_apply, e1]
  have e2 : runS p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x, get f x ω))) =
      runS p A (fun f x => (unif X).bind fun y => (unif Ω).map fun ω => (V f x ω, (f, x, y))) := by
    apply runS_congr
    intro f x hf hx
    exact (unif_resample (get f x) (set f x) (h1 f x) (h2 f x) (h3 f x)
      (fun ω y => (V f x ω, (f, x, y))) (fun ω y y' => by simp only [hV f x ω y' hf hx])).symm
  rw [e2, ← defer_runS]
  have e3 : ∀ y : X, runS p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x, y))) =
      (runS p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x)))).map
        (fun r : List Bool × Option (Circuit × List Bool) =>
          (r.1, r.2.map fun s : Circuit × List Bool => (s.1, s.2, y))) := fun y =>
    (runS_mapState p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x)))
      (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x, y)))
      (fun s : Circuit × List Bool => (s.1, s.2, y)) (fun f x _ _ => by rw [PMF.map_comp]; rfl)).symm
  simp only [e3]
  set R0 := runS p A (fun f x => (unif Ω).map fun ω => (V f x ω, (f, x)))
  have e4 : ((unif X).bind fun y => R0.map (fun r : List Bool × Option (Circuit × List Bool) =>
      (r.1, r.2.map fun s : Circuit × List Bool => (s.1, s.2, y)))) =
      R0.bind fun r => (unif X).map fun y =>
        (r.1, r.2.map fun s : Circuit × List Bool => (s.1, s.2, y)) := by
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  rw [e4]
  apply toOuterMeasure_bind_le
  rintro ⟨Y, _ | ⟨f, x⟩⟩
  · rw [PMF.toOuterMeasure_map_apply]
    have : ((fun y : X => ((Y, Option.map (fun s : Circuit × List Bool => (s.1, s.2, y)) none) :
        List Bool × Option (Circuit × List Bool × X))) ⁻¹'
        {r | ∃ f x y, r.2 = some (f, x, y) ∧ P f x r.1 y}) = ∅ := by
      ext y; simp
    rw [this, MeasureTheory.measure_empty]
    exact bot_le
  · rw [PMF.toOuterMeasure_map_apply]
    have : ((fun y : X => ((Y, Option.map (fun s : Circuit × List Bool => (s.1, s.2, y)) (some (f, x))) :
        List Bool × Option (Circuit × List Bool × X))) ⁻¹'
        {r | ∃ f x y, r.2 = some (f, x, y) ∧ P f x r.1 y}) = {y | P f x Y y} := by
      ext y; simp
    rw [this]
    exact hP f x Y

/-- A uniform word of `m` bits equals a given word with probability at most `2^{-m}`. -/
theorem unif_ofFn_le (m : ℕ) (w : List Bool) :
    (unif (Fin m → Bool)).toOuterMeasure {y | w = List.ofFn y} ≤ ((2 : ENNReal) ^ m)⁻¹ := by
  by_cases h : ∃ y0 : Fin m → Bool, w = List.ofFn y0
  · obtain ⟨y0, rfl⟩ := h
    have : {y : Fin m → Bool | List.ofFn y0 = List.ofFn y} = {y0} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, List.ofFn_inj]
      exact eq_comm
    rw [this, PMF.toOuterMeasure_apply_singleton, Probability.PMF.uniformOfFintype_apply]
    simp [Fintype.card_bool, Fintype.card_fin]
  · have : {y : Fin m → Bool | w = List.ofFn y} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨y, h'⟩
    rw [this, MeasureTheory.measure_empty]
    exact bot_le

/-- An invariant of the states of an oracle holds at the end of every run. -/
theorem runWith_inv {Q σ α : Type} (O : Q → StateT σ PMF (List Bool)) (I : σ → Prop)
    (hO : ∀ q s, I s → ∀ r ∈ (O q s).support, I r.2)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, I s → ∀ r ∈ (ProbOracleComp.runWith O P s).support, I r.2 := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s hs r hr; simp at hr; rw [hr]; exact hs
  | sample_bind n cont ih =>
    intro s hs r hr
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨i, -, hr⟩ := hr
    exact ih i s hs r hr
  | query_bind q cont ih =>
    intro s hs r hr
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hr
    rw [PMF.mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    exact ih a.1 a.2 (hO q s hs a ha) r hr

/-- **The secrets kept are those of well-formed queries**: if every answer law to a well-formed
query keeps a secret satisfying `I f x`, every final state does. -/
theorem runS_inv {S : Type} (p : Params) (A : Machine 1)
    (ans : Circuit → List Bool → PMF (List Bool × S)) (I : Circuit → List Bool → S → Prop)
    (hI : ∀ f x, IsCircuit p f → IsInput p x → ∀ c ∈ (ans f x).support, I f x c.2) :
    ∀ r ∈ (runS p A ans).support, ∀ s ∈ r.2, ∃ f x, I f x s := by
  intro r hr
  refine runWith_inv (oneShotS p ans) (fun st => ∀ s ∈ st, ∃ f x, I f x s) ?_ _ none
    (by simp) r hr
  intro q st hst r hr
  cases st with
  | some s => simp only [oneShotS, PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact hst
  | none =>
    simp only [oneShotS] at hr
    rcases hq : authQuery p q.2 with _ | ⟨f, x⟩
    · rw [hq] at hr
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      rw [hr]; simp
    · rw [hq] at hr
      obtain ⟨hf, hx⟩ := authQuery_valid hq
      simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      intro s hs
      simp only [Option.mem_def, Option.some.injEq] at hs
      exact ⟨f, x, hs ▸ hI f x hf hx c hc⟩

/-! ### Forgeries reveal an inactive key -/

/-- The token at output position `t` of a word `Ŷ`, as `Decode` reads it. -/
noncomputable def tokAt (p : Params) (Y : List Bool) (t : ℕ) : List Bool :=
  ((decodeArgs p.outputs Y).getD []).getD t []

/-- The output wire at position `t`. -/
def outW (f : Circuit) (t : ℕ) : ℕ := f.outs.getD t 0

/-- `Ŷ` reveals at position `t` the key of the inactive token of the output wire `o_t` (on the
input `x`, with the randomness `ρ`). -/
def ForgeAt (p : Params) {κ : ℕ} (f : Circuit) (x : List Bool) (ρ : Rand p κ) (Y : List Bool)
    (t : ℕ) : Prop :=
  (tokAt p Y t).tail = kOf ρ (outW f t) (!val f x (outW f t))

/-- `Ŷ` reveals the key of an inactive output token. -/
def Forge (p : Params) {κ : ℕ} (f : Circuit) (x : List Bool) (ρ : Rand p κ) (Y : List Bool) :
    Prop :=
  ∃ t < p.outputs, ForgeAt p f x ρ Y t

theorem decodeArgs_some {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : xs.length = n ∧ encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hh
  cases h
  exact Classical.choose_spec hh

theorem decBit_some {t y : List Bool} {b : Bool} (h : decBit t y = some b) :
    y = pick t false ∨ y = pick t true := by
  unfold decBit at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2

theorem decAll_some : ∀ (ts ys : List (List Bool)) (bs : List Bool), decAll ts ys = some bs →
    ys.length = ts.length ∧ ∀ t, t < ys.length →
      ys.getD t [] = pick (ts.getD t []) false ∨ ys.getD t [] = pick (ts.getD t []) true
  | [], [], _, _ => ⟨rfl, fun t ht => by simp at ht⟩
  | t0 :: ts, y :: ys, bs, h => by
    simp only [decAll] at h
    rcases h1 : decBit t0 y with _ | b <;> rcases h2 : decAll ts ys with _ | bs' <;>
      simp [h1, h2] at h
    obtain ⟨hl, hr⟩ := decAll_some ts ys bs' h2
    refine ⟨by simp [hl], fun t ht => ?_⟩
    rcases t with _ | t
    · simpa using decBit_some h1
    · simpa using hr t (by simpa using ht)
  | [], _ :: _, _, h => by simp [decAll] at h
  | _ :: _, [], _, h => by simp [decAll] at h

/-- **A forgery accepted by `Decode` reveals an inactive output key.** -/
theorem forge_of_win {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    (hF : FLen ι κ F) {f : Circuit} (hf : IsCircuit p f) (ρ : Rand p κ) {x : List Bool}
    (hx : IsInput p x) (Y : List Bool)
    (hdec : ¬ IsReject (decodeFn p (garbleFn p ι F f ρ).2.2 Y))
    (hne : Y ≠ evalFn p ι κ F (garbleFn p ι F f ρ).1 (encodeFn p (garbleFn p ι F f ρ).2.1 x)) :
    Forge p f x ρ Y := by
  rw [evalFn_garble p ι κ F hF f hf ρ x hx] at hne
  unfold decodeFn at hdec
  simp only [garbleFn] at hdec
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1]), Option.getD_some] at hdec
  rcases hY : decodeArgs p.outputs Y with _ | ys
  · simp [hY, IsReject] at hdec
  rw [hY] at hdec
  rcases hd : decAll (f.outs.map (pairW (tokOf (rOf ρ) (kOf ρ)))) ys with _ | bs
  · simp [hd, IsReject] at hdec
  obtain ⟨hlen, hpick⟩ := decAll_some _ _ _ hd
  obtain ⟨hyl, hyenc⟩ := decodeArgs_some hY
  by_contra hno
  apply hne
  rw [← hyenc]
  congr 1
  apply List.ext_getElem (by simpa using hlen)
  intro t h1 h2
  have ht : t < p.outputs := hyl ▸ h1
  have hto : t < f.outs.length := by simpa [hlen] using h1
  have hp := hpick t h1
  have hts : (f.outs.map (pairW (tokOf (rOf ρ) (kOf ρ)))).getD t [] =
      pairW (tokOf (rOf ρ) (kOf ρ)) f.outs[t] := by
    simp [List.getD_eq_getElem?_getD, hto]
  have hyt : ys.getD t [] = ys[t] := by simp [List.getD_eq_getElem?_getD, h1]
  rw [hts, pick_pairW, pick_pairW, hyt] at hp
  have hnf : ¬ ForgeAt p f x ρ Y t := fun h => hno ⟨t, ht, h⟩
  have ho : outW f t = f.outs[t] := by simp [outW, List.getD_eq_getElem?_getD, hto]
  unfold ForgeAt tokAt at hnf
  rw [hY, Option.getD_some, hyt, ho] at hnf
  simp only [List.getElem_map]
  rcases hp with h | h <;> rw [h] at hnf ⊢ <;> cases hv : val f x f.outs[t] <;>
    simp_all [tokOf]

/-! ### The real game and hybrid `0` -/

/-- The answer law of the real challenger of Attack Game 23.2, keeping `(F, X, d)`. -/
noncomputable def realAuthAns (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (x : List Bool) : PMF (List Bool × Garbled) :=
  (garbleLaw p ι κ F f).map fun g =>
    (encodeTuple [g.1, encodeFn p g.2.1 x], (g.1, encodeFn p g.2.1 x, g.2.2))

/-- **The real challenger is one-shot**, answering from `realAuthAns`. -/
theorem authOracle_eq {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {impl : Impl sig} (hl : Laws p ι κ F impl) :
    authOracle p impl = oneShotS p (realAuthAns p ι κ F) := by
  funext q s
  cases s with
  | some g => rfl
  | none =>
    unfold authOracle oneShotS authQuery
    rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨wf, _ | ⟨x, _ | ⟨y, rest⟩⟩⟩⟩
    all_goals simp only [hq]
    rcases hf : decodeBy encCircuit wf with _ | f
    · rfl
    · dsimp only
      by_cases hv : IsCircuit p f ∧ IsInput p x
      · rw [if_pos hv, if_pos hv]
        dsimp only
        rw [hl.garble f hv.1, realAuthAns, PMF.map_comp, ← PMF.bind_pure_comp]
        congr 1
        funext g
        rw [hl.encode, PMF.pure_map]
        rfl
      · rw [if_neg hv, if_neg hv]

/-- The answer of hybrid `i`, keeping the circuit, the input and the whole randomness. -/
noncomputable def ansH (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (i : ℕ)
    (f : Circuit) (x : List Bool) : PMF (List Bool × (Circuit × List Bool × HR p ι κ)) :=
  (unif (HR p ι κ)).map fun σ => (hybView p ι κ F f (val f x) i σ, (f, x, σ))

/-- The event that the final output reveals an inactive output key. -/
def ForgeE (p : Params) {ι κ : ℕ} (r : List Bool × Option (Circuit × List Bool × HR p ι κ)) :
    Prop :=
  ∃ f x σ, r.2 = some (f, x, σ) ∧ Forge p f x σ.1 r.1

/-- Hybrid `0` is the real answer, pointwise. -/
theorem hybView_zero (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (x : List Bool) (hx : IsInput p x) (σ : HR p ι κ) :
    hybView p ι κ F f (val f x) 0 σ =
      encodeTuple [(garbleFn p ι F f σ.1).1, encodeFn p (garbleFn p ι F f σ.1).2.1 x] := by
  have hxl : x.length = p.inputs := hx
  simp only [garbleFn, hybView, viewW]
  rw [encodeFn_garble p _ x hx]
  have hm : maskH (p := p) F (val f x) 0 σ = fun w u z => F (kOf σ.1 w u) z := by
    funext w u z; simp [maskH, idl]
  have hd : idl (val f x) 0 = fun _ _ => false := by funext w u; simp [idl]
  rw [hm, hd]
  have hX : ((List.range (p.inputs + 1)).map fun w => tokOf (rOf σ.1) (kOf σ.1) w (val f x w)) =
      (List.range (true :: x).length).map fun w =>
        tokOf (rOf σ.1) (kOf σ.1) w ((true :: x).getD w true) := by
    simp only [List.length_cons, hxl]
    apply List.map_congr_left
    intro w hw
    rw [List.mem_range] at hw
    rw [val_input f x (by omega)]
  rw [hX]

theorem prob_le_prob {α β : Type} (μ : PMF α) (ν : PMF β) (E : α → Prop) (E' : β → Prop)
    (h : μ.toOuterMeasure {a | E a} ≤ ν.toOuterMeasure {b | E' b}) : prob μ E ≤ prob ν E' := by
  unfold prob
  refine ENNReal.toReal_mono ?_ h
  rw [PMF.toOuterMeasure_apply]
  exact ν.tsum_coe_indicator_ne_top _

/-- **The real game is bounded by hybrid `0`**: winning Attack Game 23.2 reveals an inactive
output key (`ForgeE`) in the run against the challenger answering from hybrid `0`. -/
theorem authWin_le {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {impl : Impl sig} (hl : Laws p ι κ F impl) (hF : FLen ι κ F) (A : Machine 1) :
    (authExp p impl A).toOuterMeasure {o | AuthWins o} ≤
      (runS p A (ansH p ι κ F 0)).toOuterMeasure {r | ForgeE p r} := by
  let ψ0 : Circuit × List Bool × HR p ι κ → Garbled := fun s =>
    ((garbleFn p ι F s.1 s.2.2.1).1, encodeFn p (garbleFn p ι F s.1 s.2.2.1).2.1 s.2.1,
      (garbleFn p ι F s.1 s.2.2.1).2.2)
  have e1 : runS p A (realAuthAns p ι κ F) =
      (runS p A (ansH p ι κ F 0)).map (fun r => (r.1, r.2.map ψ0)) := by
    refine (runS_mapState p A _ _ ψ0 (fun f x hf hx => ?_)).symm
    unfold ansH realAuthAns garbleLaw
    rw [PMF.map_comp, PMF.map_comp]
    have : ((fun c : List Bool × (Circuit × List Bool × HR p ι κ) => (c.1, ψ0 c.2)) ∘
        fun σ : HR p ι κ => (hybView p ι κ F f (val f x) 0 σ, (f, x, σ))) =
        fun σ => ((fun g : Garbled => (encodeTuple [g.1, encodeFn p g.2.1 x],
          (g.1, encodeFn p g.2.1 x, g.2.2))) ∘ garbleFn p ι F f) σ.1 := by
      funext σ
      simp only [Function.comp_apply, ψ0]
      rw [hybView_zero p ι κ F f x hx σ]
    rw [this, unif_prod_map_fst]
  let Φ : List Bool × Option Garbled → AuthOutcome := fun r =>
    match r.2 with
    | some (F', X, d) => (true, r.1, evalFn p ι κ F F' X, decodeFn p d r.1)
    | none => (false, r.1, [], [])
  have e2 : authExp p impl A = (runS p A (realAuthAns p ι κ F)).map Φ := by
    unfold authExp
    rw [authOracle_eq hl, ← PMF.bind_pure_comp]
    congr 1
    funext r
    rcases r with ⟨Y, _ | ⟨F', X, d⟩⟩
    · rfl
    · simp only [hl.eval, hl.decode, PMF.pure_bind, PMF.pure_map, Function.comp_apply, Φ]
  rw [e2, e1, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro ⟨Y, st⟩ ⟨hw, hr⟩
  have hinv := runS_inv p A (ansH p ι κ F 0)
    (fun f x s => s.1 = f ∧ s.2.1 = x ∧ IsCircuit p f ∧ IsInput p x)
    (fun f x hf hx c hc => by
      unfold ansH at hc
      rw [PMF.support_map] at hc
      obtain ⟨σ, -, rfl⟩ := hc
      exact ⟨rfl, rfl, hf, hx⟩) _ hr
  rcases st with _ | ⟨f, x, σ⟩
  · simp [Φ, AuthWins] at hw
  · obtain ⟨f', x', rfl, rfl, hf, hx⟩ := hinv _ rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, Option.map_some, Φ,
      AuthWins, ψ0] at hw
    exact ⟨f, x, σ, rfl, forge_of_win hF hf σ.1 hx Y hw.2.2 hw.2.1⟩

end Foundations.Yao
