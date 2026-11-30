import Definitions.Def_Foundations_Impl_Yao_Last
import Definitions.Def_Foundations_Cipher_Perfect
import Mathlib.Algebra.Order.Chebyshev

/-!
# Yao's garbled circuits are oblivious if the PRF is secure (law level)

The obliviousness of the standard-model `Garble0` of `Def_Foundations_Impl_Yao` (Boneh–Shoup
Section 23.3.4; Attack Game 23.1 / Definition 23.2), from the hybrids of
`Def_Foundations_Impl_Yao_Hybrid`, `…_Shift` and `…_Last`, with the PRF
`F : {0,1}^κ × {0,1}^{ι+3} → {0,1}^{κ+1}` (`prfParams k κ ι`, `k` its bits of security).

## The games

The challenger of Attack Game 23.1 uses its randomness for one answer only, so every experiment
here is `A` run against `oneShot p ans b`: the first well-formed query `(f, x⁽⁰⁾, x⁽¹⁾)` is answered
from the law `ans f x⁽ᵇ⁾` (`oblOracle_eq`: the real challenger is `oneShot p (realAns …) b`).
`defer_oneShot` moves a secret drawn up front (the PRF key, the random function of the PRF game)
into the single answer.

## The reductions

For each wire `j < W` (`W = n + 1 + s`) and each `b`, the PRF adversary `B_{j,b}` runs `A`, answers
its query by the answer of step `j` (`stepAns`, which needs the PRF only at the points of the
rows using the inactive key of wire `j`, asked to its own oracle) and outputs what `A` outputs.
`ReductionLaw p ι κ pf A B j b` states exactly this law, for every oracle function `h`. Then
(`prf_real_side`, `prf_ideal_side`)

  `Pr[B_{j,b} → 1 | real PRF] = Pr[A → 1 | hybrid j, x⁽ᵇ⁾]`,
  `Pr[B_{j,b} → 1 | random function] = Pr[A → 1 | hybrid j+1, x⁽ᵇ⁾]`,

hybrid `0` is the real game and hybrid `W` is the same for `x⁽⁰⁾` and `x⁽¹⁾`, so (telescoping)

  `Adv_A = Σ_j PRFadv[B_{j,0}] − Σ_j PRFadv[B_{j,1}]`   (signed advantages).

## Security in bits (`oblivious_of_reduction`)

If the PRF has `k` bits, every `B_{j,b}` costs at most `c · cost A`, and

  `2^λ · 4 W² · c ≤ 2^k`,

then the garbling scheme has `λ` bits of obliviousness: by Cauchy–Schwarz
`Adv_A² ≤ 2W Σ_j adv(B_{j,0})² + 2W Σ_j adv(B_{j,1})² ≤ 4 W² · c · cost A / 2^k`. The loss is
`2 + 2 log₂ W + log₂ c` bits: `log₂ W` bits of advantage per hybrid chain, twice for the two
chains `x⁽⁰⁾ → sim` and `sim → x⁽¹⁾`, squared.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-! ### One-shot challengers -/

open Classical in
/-- The challenger of Attack Game 23.1 answering the first well-formed query `(f, x⁽⁰⁾, x⁽¹⁾)` from
the law `ans f x⁽ᵇ⁾`; the state records whether it has answered. -/
noncomputable def oneShot (p : Params) (ans : Circuit → List Bool → PMF (List Bool)) (b : Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 3 q.2 with
    | some [wf, x₀, x₁] =>
      match decodeBy encCircuit wf with
      | some f =>
        if IsCircuit p f ∧ IsInput p x₀ ∧ IsInput p x₁ then
          (ans f (if b then x₁ else x₀)).map fun c => (c, true)
        else PMF.pure ([], done)
      | none => PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- The experiment against `oneShot p ans b`. -/
noncomputable def expA (p : Params) (A : Machine 1) (ans : Circuit → List Bool → PMF (List Bool))
    (b : Bool) : PMF (List Bool × Bool) :=
  A.runWith (oneShot p ans b) (paramsWord p) false

/-- The shape of a one-shot oracle at `false`, whatever its answer laws: either it answers `[]`
without moving, or it answers from `ans f x` for one `(f, x)` and moves to `true`. -/
theorem oneShot_shape (p : Params) (b : Bool) (q : Fin 1 × List Bool) :
    (∀ ans, oneShot p ans b q false = PMF.pure ([], false)) ∨
      ∃ f x, ∀ ans, oneShot p ans b q false = (ans f x).map fun c => (c, true) := by
  unfold oneShot
  simp only [Bool.false_eq_true, ite_false]
  rcases hq : decodeArgs 3 q.2 with _ | ⟨_ | ⟨wf, _ | ⟨x₀, _ | ⟨x₁, _ | ⟨y, rest⟩⟩⟩⟩⟩
  · exact Or.inl fun _ => by simp only [hq]
  · exact Or.inl fun _ => by simp only [hq]
  · exact Or.inl fun _ => by simp only [hq]
  · exact Or.inl fun _ => by simp only [hq]
  · rcases hf : decodeBy encCircuit wf with _ | f
    · exact Or.inl fun _ => by simp only [hq, hf]
    · by_cases hv : IsCircuit p f ∧ IsInput p x₀ ∧ IsInput p x₁
      · exact Or.inr ⟨f, _, fun ans => by simp only [hq, hf]; rw [if_pos hv]⟩
      · exact Or.inl fun ans => by simp only [hq, hf]; rw [if_neg hv]
  · exact Or.inl fun _ => by simp only [hq]

theorem oneShot_done (p : Params) (ans : Circuit → List Bool → PMF (List Bool)) (b : Bool)
    (q : Fin 1 × List Bool) : oneShot p ans b q true = PMF.pure ([], true) := by
  simp [oneShot]

/-- **Deferring a one-shot secret**: averaging over `θ ← μ` the run against `oneShot p (ans θ) b`
is the run against the challenger answering from the average law. -/
theorem defer_oneShot {Θ α : Type} (p : Params) (μ : PMF Θ)
    (ans : Θ → Circuit → List Bool → PMF (List Bool)) (b : Bool)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α) :
    μ.bind (fun θ => ProbOracleComp.runWith (oneShot p (ans θ) b) P false) =
      ProbOracleComp.runWith (oneShot p (fun f x => μ.bind fun θ => ans θ f x) b) P false := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases oneShot_shape p b q with h | ⟨f, x, h⟩
    · have e : ∀ an : Circuit → List Bool → PMF (List Bool), (oneShot p an b q false).bind
          (fun y => ProbOracleComp.runWith (oneShot p an b) (cont y.1) y.2) =
          ProbOracleComp.runWith (oneShot p an b) (cont []) false := by
        intro an
        erw [h an]
        rw [PMF.pure_bind]
      simp only [e]
      exact ih []
    · let G : List Bool → PMF (α × Bool) := fun c =>
        ProbOracleComp.runWith (fun _ _ => PMF.pure ([], true)) (cont c) true
      have e : ∀ an : Circuit → List Bool → PMF (List Bool), (oneShot p an b q false).bind
          (fun y => ProbOracleComp.runWith (oneShot p an b) (cont y.1) y.2) = (an f x).bind G := by
        intro an
        erw [h an]
        rw [PMF.bind_map]
        congr 1
        funext c
        exact OneShot.runWith_done_congr _ _ (oneShot_done p an b) (fun _ => rfl) (cont c)
      simp only [e]
      rw [← PMF.bind_bind]

/-- Two one-shot challengers answering alike on well-formed queries are equal. -/
theorem oneShot_ext (p : Params) (ans ans' : Circuit → List Bool → PMF (List Bool)) (b b' : Bool)
    (h : ∀ f x₀ x₁, IsCircuit p f → IsInput p x₀ → IsInput p x₁ →
      ans f (if b then x₁ else x₀) = ans' f (if b' then x₁ else x₀)) :
    oneShot p ans b = oneShot p ans' b' := by
  funext q s
  cases s
  · unfold oneShot
    simp only [Bool.false_eq_true, ite_false]
    rcases hq : decodeArgs 3 q.2 with _ | ⟨_ | ⟨wf, _ | ⟨x₀, _ | ⟨x₁, _ | ⟨y, rest⟩⟩⟩⟩⟩
    all_goals simp only [hq]
    rcases hf : decodeBy encCircuit wf with _ | f
    · rfl
    · dsimp only
      by_cases hv : IsCircuit p f ∧ IsInput p x₀ ∧ IsInput p x₁
      · rw [if_pos hv, if_pos hv, h f x₀ x₁ hv.1 hv.2.1 hv.2.2]
      · rw [if_neg hv, if_neg hv]
  · rw [oneShot_done, oneShot_done]

/-- **The real challenger is one-shot**, answering from `realAns`. -/
theorem oblOracle_eq {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {impl : Impl sig} (hl : Laws p ι κ F impl) (b : Bool) :
    oblOracle p impl b = oneShot p (realAns p ι κ F) b := by
  funext q s
  cases s
  · unfold oblOracle oneShot
    simp only [Bool.false_eq_true, ite_false]
    rcases hq : decodeArgs 3 q.2 with _ | ⟨_ | ⟨wf, _ | ⟨x₀, _ | ⟨x₁, _ | ⟨y, rest⟩⟩⟩⟩⟩
    all_goals simp only [hq]
    rcases hf : decodeBy encCircuit wf with _ | f
    · rfl
    · dsimp only
      by_cases hv : IsCircuit p f ∧ IsInput p x₀ ∧ IsInput p x₁
      · rw [if_pos hv, if_pos hv, hl.garble f hv.1, realAns, PMF.map_comp, ← PMF.bind_pure_comp]
        congr 1
        funext g
        rw [hl.encode, PMF.pure_map]
        rfl
      · rw [if_neg hv, if_neg hv]
  · simp [oblOracle, oneShot]

/-! ### Outputs -/

/-- `outputsOne` reads only the law of the output. -/
theorem outputsOne_eq_map {σ : Type} (r : PMF (List Bool × σ)) :
    outputsOne r = ((r.map Prod.fst).toOuterMeasure {y | y = [true]}).toReal := by
  unfold outputsOne prob
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem outputsOne_congr {σ τ : Type} (r : PMF (List Bool × σ)) (r' : PMF (List Bool × τ))
    (h : r.map Prod.fst = r'.map Prod.fst) : outputsOne r = outputsOne r' := by
  rw [outputsOne_eq_map, outputsOne_eq_map, h]

theorem bind_congr_support {α β : Type} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext x
  rw [PMF.bind_apply, PMF.bind_apply]
  congr 1
  funext a
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, zero_mul, zero_mul]

/-! ### The PRF reductions -/

/-- The PRF used by the garbling scheme: keys `{0,1}^κ`, inputs `{0,1}^{ι+3}`, outputs
`{0,1}^{κ+1}`, with `k` bits of security. -/
def prfParams (k κ ι : ℕ) : PRF.Params := { secBits := k, keyLen := κ, inLen := ι + 3, outLen := κ + 1 }

/-- **The law of the PRF adversary `B` of step `j` (wire `j`) in Experiment `b`**: for every oracle
function `h`, `B` against the PRF challenger answering `h` outputs what `A` outputs against the
challenger of step `j` with `h` (`stepAns`) on the input `x⁽ᵇ⁾`. -/
def ReductionLaw (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (k : ℕ)
    (A B : Machine 1) (j : Fin (nW p)) (b : Bool) : Prop :=
  ∀ h : List Bool → List Bool,
    (B.runWith (PRF.evalOracle (ι + 3) fun z => PMF.pure (h z))
        (PRF.paramsWord (prfParams k κ ι)) ()).map Prod.fst =
      (expA p A (fun f x => stepAns p ι κ F f (val f x) j h) b).map Prod.fst

theorem consistent_val' {p : Params} (f : Circuit) {x : List Bool} (hx : IsInput p x) :
    Consistent p.inputs (val f x) 0 f.gates := by
  have := consistent_val f x
  rwa [show x.length = p.inputs from hx] at this

section Sides

variable {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool} {A B : Machine 1}
  {j : Fin (nW p)} {b : Bool}

/-- **Real PRF side**: `B` against the real PRF behaves as `A` in hybrid `j`. -/
theorem prf_real_side (g : Impl PRF.sig) (hc : PRFComputes (prfParams k κ ι) g F)
    (hB : ReductionLaw p ι κ F k A B j b) :
    outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) B) =
      outputsOne (expA p A (fun f x => hyb p ι κ F f (val f x) j) b) := by
  apply outputsOne_congr
  unfold PRF.prfExp PRF.realFun
  rw [PMF.bind_map]
  show PMF.map Prod.fst ((uniformWord κ).bind ((fun g' => B.runWith (PRF.evalOracle (ι + 3) g')
      (PRF.paramsWord (prfParams k κ ι)) ()) ∘ fun k' => PRF.eval (prfParams k κ ι) g k')) = _
  have e1 : ((uniformWord κ).bind ((fun g' => B.runWith (PRF.evalOracle (ι + 3) g')
      (PRF.paramsWord (prfParams k κ ι)) ()) ∘ fun k' => PRF.eval (prfParams k κ ι) g k')) =
      (uniformWord κ).bind fun k' => B.runWith (PRF.evalOracle (ι + 3) fun z => PMF.pure (F k' z))
        (PRF.paramsWord (prfParams k κ ι)) () := by
    apply bind_congr_support
    intro k' hk'
    have hkl : k'.length = κ := BitString.length_of_mem_support_uniformList hk'
    simp only [Function.comp_apply]
    congr 1
    funext q s
    unfold PRF.evalOracle
    split_ifs with hl
    · rw [hc k' q.2 hkl hl]
    · rfl
  have e2 : ((uniformWord κ).bind fun k' => (B.runWith (PRF.evalOracle (ι + 3) fun z =>
      PMF.pure (F k' z)) (PRF.paramsWord (prfParams k κ ι)) ()).map Prod.fst) =
      (uniformWord κ).bind fun k' =>
        (expA p A (fun f x => stepAns p ι κ F f (val f x) j (F k')) b).map Prod.fst :=
    congrArg _ (funext fun k' => hB (F k'))
  rw [e1, PMF.map_bind, e2, ← PMF.map_bind]
  congr 1
  unfold expA Machine.runWith
  rw [defer_oneShot]
  refine congrArg (fun O => ProbOracleComp.runWith O (A.machine.runOracle A.time (paramsWord p))
    false) (oneShot_ext p _ _ b b ?_)
  intro f x₀ x₁ hf h₀ h₁
  have hx : IsInput p (if b then x₁ else x₀) := by cases b <;> simpa
  exact stepAns_real p ι κ F f _ (consistent_val' f hx) j

/-- **Ideal PRF side**: `B` against a random function behaves as `A` in hybrid `j + 1`. -/
theorem prf_ideal_side (hF : FLen ι κ F) (hs : p.gates ≤ 2 ^ ι)
    (hB : ReductionLaw p ι κ F k A B j b) :
    outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) B) =
      outputsOne (expA p A (fun f x => hyb p ι κ F f (val f x) (j + 1)) b) := by
  apply outputsOne_congr
  unfold PRF.prfExp PRF.idealFun
  rw [PMF.bind_map]
  show PMF.map Prod.fst ((unif (Fn ι κ)).bind fun R => B.runWith (PRF.evalOracle (ι + 3) fun z =>
      PMF.pure (rfW R z)) (PRF.paramsWord (prfParams k κ ι)) ()) = _
  have e2 : ((unif (Fn ι κ)).bind fun R => (B.runWith (PRF.evalOracle (ι + 3) fun z =>
      PMF.pure (rfW R z)) (PRF.paramsWord (prfParams k κ ι)) ()).map Prod.fst) =
      (unif (Fn ι κ)).bind fun R =>
        (expA p A (fun f x => stepAns p ι κ F f (val f x) j (rfW R)) b).map Prod.fst :=
    congrArg _ (funext fun R => hB (rfW R))
  rw [PMF.map_bind, e2, ← PMF.map_bind]
  congr 1
  unfold expA Machine.runWith
  rw [defer_oneShot]
  refine congrArg (fun O => ProbOracleComp.runWith O (A.machine.runOracle A.time (paramsWord p))
    false) (oneShot_ext p _ _ b b ?_)
  intro f x₀ x₁ hf h₀ h₁
  have hx : IsInput p (if b then x₁ else x₀) := by cases b <;> simpa
  exact stepAns_ideal p ι κ F f _ hF hf hs j

end Sides

/-! ### The advantage, exactly -/

/-- PRF well-formedness gives the lengths `κ + 1` of `F`. -/
theorem fLen_of {k κ ι : ℕ} {g : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) g F) (hw : PRF.WellFormed (prfParams k κ ι) g) :
    FLen ι κ F := fun k' z hk hz => hw k' z hk hz (F k' z) (by rw [hc k' z hk hz]; simp)

section Advantage

variable {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool} {impl : Impl sig}
  {g : Impl PRF.sig}

/-- The probability that `A` outputs `1` in hybrid `i` with the input `x⁽ᵇ⁾`. -/
noncomputable def hybOut (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (A : Machine 1) (b : Bool) (i : ℕ) : ℝ :=
  outputsOne (expA p A (fun f x => hyb p ι κ F f (val f x) i) b)

theorem oblExp_out (hl : Laws p ι κ F impl) (A : Machine 1) (b : Bool) :
    outputsOne (oblExp p impl b A) = hybOut p ι κ F A b 0 := by
  unfold oblExp hybOut expA
  rw [oblOracle_eq hl, oneShot_ext p _ (fun f x => hyb p ι κ F f (val f x) 0) b b
    (fun f x₀ x₁ hf h₀ h₁ => realAns_eq_hyb0 p ι κ F f (if b then x₁ else x₀)
      (by cases b <;> simpa))]

theorem hybOut_last (A : Machine 1) :
    hybOut p ι κ F A false (nW p) = hybOut p ι κ F A true (nW p) := by
  unfold hybOut expA
  rw [oneShot_ext p _ (fun f x => hyb p ι κ F f (val f x) (nW p)) false true
    (fun f x₀ x₁ hf h₀ h₁ => hyb_last F f _ _ hf (consistent_val' f h₀) (consistent_val' f h₁))]

/-- **The hybrid argument, exactly**: the advantage of `A` against obliviousness is the signed sum of
the PRF advantages of the `2W` reductions. -/
theorem adv_eq (hl : Laws p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
    (hF : FLen ι κ F) (hs : p.gates ≤ 2 ^ ι) (A : Machine 1) (Bf : Fin (nW p) → Bool → Machine 1)
    (hB : ∀ j b, ReductionLaw p ι κ F k A (Bf j b) j b) :
    outputsOne (oblExp p impl false A) - outputsOne (oblExp p impl true A) =
      (∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g)
          (Bf j false)) - outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι))
          (Bf j false)))) -
      ∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g)
          (Bf j true)) - outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι))
          (Bf j true))) := by
  have hstep : ∀ b, (∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι)
      (PRF.realFun (prfParams k κ ι) g) (Bf j b)) - outputsOne (PRF.prfExp (prfParams k κ ι)
      (PRF.idealFun (prfParams k κ ι)) (Bf j b)))) =
      hybOut p ι κ F A b 0 - hybOut p ι κ F A b (nW p) := by
    intro b
    have : ∀ j : Fin (nW p), outputsOne (PRF.prfExp (prfParams k κ ι)
        (PRF.realFun (prfParams k κ ι) g) (Bf j b)) - outputsOne (PRF.prfExp (prfParams k κ ι)
        (PRF.idealFun (prfParams k κ ι)) (Bf j b)) =
        hybOut p ι κ F A b j - hybOut p ι κ F A b (j + 1) := by
      intro j
      rw [prf_real_side g hc (hB j b), prf_ideal_side hF hs (hB j b)]
      rfl
    simp only [this]
    rw [Fin.sum_univ_eq_sum_range (fun i => hybOut p ι κ F A b i - hybOut p ι κ F A b (i + 1)),
      Finset.sum_range_sub']
  rw [hstep, hstep, oblExp_out hl, oblExp_out hl, hybOut_last]
  ring

/-! ### Security in bits -/

/-- **Obliviousness of Yao's garbling scheme given the reductions** (law level): if the PRF
(computing `F`, well formed) has `k` bits, every adversary `A` has reductions `B_{j,b}` with the law
`ReductionLaw` and cost at most `c · cost A`, `s ≤ 2^ι`, and `2^λ · 4 W² · c ≤ 2^k`, then every
implementation with the laws `Laws` is oblivious with `λ` bits. -/
theorem oblivious_of_reduction (hl : Laws p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
    (hw : PRF.WellFormed (prfParams k κ ι) g) (hs : p.gates ≤ 2 ^ ι)
    (hsec : PRF.Secure (prfParams k κ ι) g) (c : ℕ)
    (hred : ∀ A : Machine 1, ∀ (j : Fin (nW p)) (b : Bool), ∃ B : Machine 1,
      ReductionLaw p ι κ F k A B j b ∧ B.cost ≤ c * A.cost)
    (hpar : (2 : ℝ) ^ p.secBits * (4 * (nW p : ℝ) ^ 2 * c) ≤ 2 ^ k) :
    Oblivious p impl := by
  intro A
  choose Bf hBf hBc using hred A
  have hF := fLen_of hc hw
  unfold IndistBits
  rw [adv_eq hl hc hF hs A Bf hBf]
  set a : Bool → Fin (nW p) → ℝ := fun b j =>
    outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) (Bf j b)) -
      outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) (Bf j b)) with ha
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hcost : (0 : ℝ) ≤ A.cost := by positivity
  have hone : ∀ b j, (2 : ℝ) ^ k * (a b j) ^ 2 ≤ c * A.cost := by
    intro b j
    have h1 := hsec (Bf j b)
    unfold IndistBits at h1
    have h2 : ((Bf j b).cost : ℝ) ≤ c * A.cost := by exact_mod_cast hBc j b
    exact h1.trans h2
  have hsum : ∀ b, (2 : ℝ) ^ k * (∑ j, a b j) ^ 2 ≤ (nW p : ℝ) ^ 2 * (c * A.cost) := by
    intro b
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a b)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hs2 : (2 : ℝ) ^ k * ∑ j, (a b j) ^ 2 ≤ (nW p : ℝ) * (c * A.cost) := by
      rw [Finset.mul_sum]
      calc ∑ j, (2 : ℝ) ^ k * (a b j) ^ 2 ≤ ∑ _j : Fin (nW p), ((c : ℝ) * A.cost) :=
            Finset.sum_le_sum fun j _ => hone b j
        _ = (nW p : ℝ) * (c * A.cost) := by simp
    calc (2 : ℝ) ^ k * (∑ j, a b j) ^ 2 ≤ (2 : ℝ) ^ k * ((nW p : ℝ) * ∑ j, (a b j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hK.le
      _ = (nW p : ℝ) * ((2 : ℝ) ^ k * ∑ j, (a b j) ^ 2) := by ring
      _ ≤ (nW p : ℝ) * ((nW p : ℝ) * (c * A.cost)) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = (nW p : ℝ) ^ 2 * (c * A.cost) := by ring
  have h0 := hsum false
  have h1 := hsum true
  set S0 := ∑ j, a false j
  set S1 := ∑ j, a true j
  have hadv : (2 : ℝ) ^ k * (S0 - S1) ^ 2 ≤ 4 * (nW p : ℝ) ^ 2 * (c * A.cost) := by
    nlinarith [sq_nonneg (S0 + S1)]
  have hfin : (2 : ℝ) ^ p.secBits * (S0 - S1) ^ 2 * 2 ^ k ≤ A.cost * 2 ^ k := by
    calc (2 : ℝ) ^ p.secBits * (S0 - S1) ^ 2 * 2 ^ k =
          (2 : ℝ) ^ p.secBits * ((2 : ℝ) ^ k * (S0 - S1) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ p.secBits * (4 * (nW p : ℝ) ^ 2 * (c * A.cost)) :=
          mul_le_mul_of_nonneg_left hadv (by positivity)
      _ = ((2 : ℝ) ^ p.secBits * (4 * (nW p : ℝ) ^ 2 * c)) * A.cost := by ring
      _ ≤ 2 ^ k * A.cost := mul_le_mul_of_nonneg_right hpar hcost
      _ = A.cost * 2 ^ k := by ring
  exact le_of_mul_le_mul_right hfin hK

end Advantage

end Foundations.Yao
