import Definitions.Def_Foundations_Impl_GGM
import Definitions.Def_Foundations_Impl_PRGParallel_SequentialLoopMachines

/-!
# The GGM tree construction (Theorem 4.10) as an explicit machine with one re-entered copy of `G`

Boneh–Shoup (v0.6), Section 4.6. For **any** implementation `g` of `Foundations.PRG` computing a
function `f` from `{0,1}^n` to `{0,1}^{2n}` (`PRGPar.Computes`, `p.outLen = 2n`), this file builds
the machine of the PRF `F(k, x) = G*(k, x)` of the tree construction (`ggmImpl`) with the laws
`GGM.IsGGM` (`isGGM_ggmImpl`) and `PRF.cost ≤ ggmC · PRG.cost(g)^6` (`cost_ggmImpl_le`).

## The machine (for `n ≥ 1`)

A *state* is `ggW t v = ⟨⟨pw, t⟩, v⟩`: the current label `t` and the input bits `v` still to be
read (`pw` the parameter word of `G`). A *round* runs `G`'s machine on the first frame `⟨pw, t⟩`
and the fixed step machine `stepM` on `⟨G(t), v⟩`, which gives `ggW (G_{v₀}(t)) v[1 ..]`. The
machine is

  `prepM ⨟ loopMachine G stepM finM stBound ℓ`

(`MLoop.loopMachine` of `Def_Foundations_MachineLoop`, one copy of `G`'s machine re-entered in
each of the `ℓ` rounds): `prepM` turns the input `⟨pw_F, k, x⟩` into `ggW k x`, and `finM` outputs
`⟨t⟩` from `ggW t []`. `prepM`, `stepM` and `finM` are fixed machines (`Glue.fixM`) on inputs of
bounded length. For `n = 0` the PRF outputs the empty word (`PRGPar.gen0M`).

## Cost

`MLoop.cost_loopMachine_le_pow` and `Machine.cost_andThenLin_le_mul`:
`PRF.cost ≤ ggmC p ℓ λ' · PRG.cost(g)^6`, `ggmC` depending only on the parameters.
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo Cslib Turing Foundations.Glue Foundations.PRGPar Foundations.Iterate

section Chain

variable (p : PRG.Params) (ell : ℕ)

/-- **A state**: `⟨⟨pw, t⟩, v⟩`. -/
def ggW (t v : List Bool) : List Bool :=
  encodeTuple [encodeTuple [PRG.paramsWord p, t], v]

/-- The bound on the states. -/
def stBound : ℕ := 2 * (2 * (PRG.paramsWord p).length + 2 * p.seedLen + 2) + 2 * ell + 2

/-- The bound on the inputs of the step. -/
def stepBound : ℕ := 2 * (2 * p.outLen + 1) + 2 * ell + 2

/-- The step: from `⟨w, v⟩`, `ggW (G_{v₀}(dec w)) v[1 ..]`. -/
noncomputable def stepF (y : List Bool) : List Bool :=
  ggW p (halfW p.seedLen (((decL y).getD 1 []).headD false)
      (StreamCipher.dec1 ((decL y).getD 0 []))) ((decL y).getD 1 []).tail

/-- The fixed machine of the step. -/
noncomputable def stepM : Machine := fixM (stepBound p ell) (stepF p) []

/-- The output from the final state: `⟨t⟩`. -/
noncomputable def finF (y : List Bool) : List Bool :=
  encodeTuple [(decL ((decL y).getD 0 [])).getD 1 []]

/-- The fixed machine of the output. -/
noncomputable def finM : Machine := fixM (stBound p ell) finF []

theorem length_ggW (t v : List Bool) :
    (ggW p t v).length = 2 * (2 * (PRG.paramsWord p).length + 2 * t.length + 2) + 2 * v.length + 2 := by
  rw [ggW, PRFMAC.length_two, PRFMAC.length_two]

theorem length_ggW_le (t v : List Bool) (ht : t.length = p.seedLen) (hv : v.length ≤ ell) :
    (ggW p t v).length ≤ stBound p ell := by
  rw [length_ggW, ht, stBound]; omega

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- The law of one round on a state: `G`'s machine on the first frame, then the step. -/
noncomputable def roundLaw (G : Machine) (x : List Bool) : PMF (List Bool) :=
  (G.run ((decL x).getD 0 [])).bind fun w =>
    (stepM p ell).run (MultiTapeTM.frame w ++ encodeTuple [(decL x).getD 1 []])

/-- **One round**: `ggW t v ↦ ggW (G_{v₀}(t)) v[1 ..]`. -/
theorem roundLaw_ggW (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (t v : List Bool) (ht : t.length = p.seedLen) (hv : v.length ≤ ell) :
    roundLaw p ell (g.machine PRG.Alg.gen) (ggW p t v) =
      PMF.pure (ggW p (halfW p.seedLen (v.headD false) (f t)) v.tail) := by
  unfold roundLaw
  simp only [ggW, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
  rw [show PMF.pure (encodeTuple [encodeTuple [PRG.paramsWord p,
        halfW p.seedLen (v.headD false) (f t)], v.tail]) =
      ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord p, t])).bind
        (fun _ => PMF.pure (encodeTuple [encodeTuple [PRG.paramsWord p,
          halfW p.seedLen (v.headD false) (f t)], v.tail])) from (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := PRGPar.out_g p g f hf hfl hL0 t ht w hw
  rw [← encodeTuple_two, stepM, run_fixM_of_le _ _ ?_]
  · congr 1
    simp only [stepF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ]
    rw [hw', ← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
    rfl
  · rw [PRFMAC.length_two, hw', Tape.Prog.length_frame, hfl _ ht, stepBound]
    omega

/-- **The rounds with the loop machine**: from `ggW k x` with `|x| = ℓ`, `ℓ` rounds reach
`ggW (G*(k, x)) []`, then `finM`. -/
theorem run_loop_gg (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen)
    (k x : List Bool) (hk : k.length = p.seedLen) (hx : x.length = ell) :
    (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepM p ell) (finM p ell) (stBound p ell) ell).run
        (ggW p k x) = (finM p ell).run (ggW p (gstar p.seedLen f k x) []) := by
  set G := g.machine PRG.Alg.gen
  set S₀ := gstar p.seedLen f k x
  have hfl' : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen :=
    fun s hs => (hfl s hs).trans hn
  let Inv : ℕ → List Bool → Prop := fun j y =>
    ∃ t v, t.length = p.seedLen ∧ v.length = j ∧ j ≤ ell ∧ y = ggW p t v ∧
      gstar p.seedLen f t v = S₀
  have hround : ∀ j y, Inv (j + 1) y → ∃ u rest, y = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => (stepM p ell).run (MultiTapeTM.frame w ++ rest)) =
        roundLaw p ell G y := by
    rintro j y ⟨t, v, -, -, -, rfl, -⟩
    refine ⟨encodeTuple [PRG.paramsWord p, t], encodeTuple [v], ?_, ?_⟩
    · rw [ggW, Tape.Prog.encodeTuple_cons]
    · simp [roundLaw, ggW, decL_encodeTuple]
  have hstep : ∀ j t v, t.length = p.seedLen → v.length = j + 1 → j + 1 ≤ ell →
      gstar p.seedLen f t v = S₀ →
      roundLaw p ell G (ggW p t v) =
        PMF.pure (ggW p (halfW p.seedLen (v.headD false) (f t)) v.tail) ∧
      Inv j (ggW p (halfW p.seedLen (v.headD false) (f t)) v.tail) := by
    intro j t v ht hv hj hS
    refine ⟨roundLaw_ggW p ell g f hf hfl hL0 t v ht (by omega), ?_⟩
    obtain ⟨a, v', rfl⟩ : ∃ a v', v = a :: v' := by
      cases v with
      | nil => simp at hv
      | cons a v' => exact ⟨a, v', rfl⟩
    refine ⟨_, v', length_halfW _ _ _ (hfl' t ht), by simpa using hv, by omega, rfl, ?_⟩
    rw [← hS]
    rfl
  have hinv : ∀ j y, Inv (j + 1) y → ∀ z ∈ (roundLaw p ell G y).support, Inv j z := by
    rintro j y ⟨t, v, ht, hv, hj, rfl, hS⟩ z hz
    obtain ⟨h1, h2⟩ := hstep j t v ht hv hj hS
    rw [h1, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact h2
  have hkp : ∀ j y, Inv j y → kpow (roundLaw p ell G) j y = PMF.pure (ggW p S₀ []) := by
    intro j
    induction j with
    | zero =>
      rintro y ⟨t, v, -, hv, -, rfl, hS⟩
      rw [List.length_eq_zero_iff.mp hv] at hS ⊢
      rw [kpow, ← hS]
      rfl
    | succ j ih =>
      rintro y ⟨t, v, ht, hv, hj, rfl, hS⟩
      obtain ⟨h1, h2⟩ := hstep j t v ht hv hj hS
      show (roundLaw p ell G _).bind _ = _
      rw [h1, PMF.pure_bind]
      exact ih _ h2
  have h0 : Inv ell (ggW p k x) := ⟨k, x, hk, hx, le_rfl, rfl, rfl⟩
  rw [MLoop.run_loopMachine (roundLaw p ell G) Inv hround hinv (stBound p ell) ell _ h0
    (length_ggW_le p ell k x hk hx.le), hkp ell _ h0, PMF.pure_bind]

end Chain

section Impl

variable (p : PRG.Params) (ell secBits' : ℕ)

/-- The bound on the inputs `⟨pw_F, k, x⟩` of `F`. -/
def inBound : ℕ :=
  2 * (PRF.paramsWord (prfParams p ell secBits')).length + 2 * p.seedLen + 2 * ell + 3

/-- The preparation: `⟨pw_F, k, x⟩ ↦ ggW k x`. -/
noncomputable def prepF (y : List Bool) : List Bool := ggW p ((decL y).getD 1 []) ((decL y).getD 2 [])

/-- The fixed machine of the preparation. -/
noncomputable def prepM : Machine := fixM (inBound p ell secBits') (prepF p) []

/-- **The machine of `F`** (`n ≥ 1`): the preparation, then the loop of `ℓ` rounds. -/
noncomputable def evalLM (G : Machine) : Machine :=
  (prepM p ell secBits').andThenLin
    (MLoop.loopMachine G (stepM p ell) (finM p ell) (stBound p ell) ell)

/-- **The tree construction of `g`** as an implementation of `Foundations.PRF`. -/
noncomputable def ggmImpl (g : Impl PRG.sig) : Impl PRF.sig where
  machine _ := if p.seedLen = 0 then PRGPar.gen0M else evalLM p ell secBits' (g.machine PRG.Alg.gen)
  deterministic a _ := by
    have hdG := g.deterministic PRG.Alg.gen rfl
    split_ifs
    · exact deterministic_fixM _ _ _
    · exact Carry.deterministic_andThenLin _ _ (deterministic_fixM _ _ _)
        (MLoop.deterministic_loopMachine _ _ _ hdG (deterministic_fixM _ _ _)
          (deterministic_fixM _ _ _) _ _)

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- **The laws of the tree construction**: `F(k, x) = G*(k, x)`. -/
theorem isGGM_ggmImpl (hn : p.outLen = 2 * p.seedLen) (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsGGM p ell secBits' f (ggmImpl p ell secBits' g) := by
  intro k x hk hx
  have hn' : p.outLen = p.seedLen + p.seedLen := by omega
  unfold PRF.eval PRF.evalWith
  rw [out1_eq_map _ _ rfl]
  simp only [ggmImpl]
  by_cases h0 : p.seedLen = 0
  · rw [if_pos h0, PRGPar.gen0M, run_fixM, PMF.pure_map]
    simp only [cut, Nat.le_zero, PRFMAC.dec1_encodeTuple_single, ite_self]
    congr 1
    have hl := length_gstar p.seedLen f (fun s hs => (hfl s hs).trans hn') x k hk
    have hl0 : (gstar p.seedLen f k x).length = 0 := by rw [hl, h0]
    exact (List.length_eq_zero_iff.mp hl0).symm
  · have hL0 : 0 < p.outLen := by omega
    rw [if_neg h0, evalLM, Machine.run_andThenLin, prepM, run_fixM_of_le _ _ (by
      rw [show (PRF.paramsWord (prfParams p ell secBits') :: [k, x]) =
        [PRF.paramsWord (prfParams p ell secBits'), k, x] from rfl, PRFMAC.length_three, hk, hx,
        inBound])]
    simp only [prepF, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero, PMF.pure_bind]
    rw [run_loop_gg p ell g f hf hfl hL0 hn' k x hk hx, finM,
      run_fixM_of_le _ _ (length_ggW_le p ell _ [] (length_gstar p.seedLen f
        (fun s hs => (hfl s hs).trans hn') x k hk) (Nat.zero_le _)), PMF.pure_map]
    simp [finF, ggW, PRFMAC.dec1_encodeTuple_single]

/-- The cost constant of `F`. -/
noncomputable def ggmC : ℕ :=
  500000 * (prepM p ell secBits').cost *
    MLoop.loopC (stepM p ell) (finM p ell) (stBound p ell) ell + PRGPar.gen0M.cost

/-- **The cost of `F`**: `≤ ggmC · PRG.cost(g)^6`. -/
theorem cost_ggmImpl_le :
    PRF.cost (ggmImpl p ell secBits' g) ≤ ggmC p ell secBits' * PRG.cost g ^ 6 := by
  have ec : PRF.cost (ggmImpl p ell secBits' g) = ((ggmImpl p ell secBits' g).machine PRF.Alg.eval).cost :=
    rfl
  have ec' : PRG.cost g = (g.machine PRG.Alg.gen).cost := rfl
  rw [ec, ec']
  set G := g.machine PRG.Alg.gen
  have hX : 1 ≤ G.cost ^ 6 := Nat.one_le_pow _ _ G.one_le_cost
  simp only [ggmImpl]
  split_ifs
  · calc PRGPar.gen0M.cost ≤ PRGPar.gen0M.cost * G.cost ^ 6 := Nat.le_mul_of_pos_right _ hX
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold ggmC; omega)
  · have h1 := Machine.cost_andThenLin_le_mul (prepM p ell secBits')
      (MLoop.loopMachine G (stepM p ell) (finM p ell) (stBound p ell) ell)
    have h2 := MLoop.cost_loopMachine_le_pow G (stepM p ell) (finM p ell) (stBound p ell) ell
    calc (evalLM p ell secBits' G).cost ≤ 500000 * (prepM p ell secBits').cost *
          (MLoop.loopMachine G (stepM p ell) (finM p ell) (stBound p ell) ell).cost := h1
      _ ≤ 500000 * (prepM p ell secBits').cost *
          (MLoop.loopC (stepM p ell) (finM p ell) (stBound p ell) ell * G.cost ^ 6) := by
          gcongr
      _ = 500000 * (prepM p ell secBits').cost *
          MLoop.loopC (stepM p ell) (finM p ell) (stBound p ell) ell * G.cost ^ 6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold ggmC; omega)

/-- **The machine of the tree construction**: for every `g` computing `f`, `ggmImpl` has the laws
of the tree construction, is well formed, and costs at most `ggmC · PRG.cost(g)^6`. -/
theorem ggmImpl_spec (hn : p.outLen = 2 * p.seedLen) (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsGGM p ell secBits' f (ggmImpl p ell secBits' g) ∧
      PRF.WellFormed (prfParams p ell secBits') (ggmImpl p ell secBits' g) ∧
      PRF.cost (ggmImpl p ell secBits' g) ≤ ggmC p ell secBits' * PRG.cost g ^ 6 := by
  have h := isGGM_ggmImpl p ell secBits' g f hn hf hfl
  exact ⟨h, wellFormed_of_isGGM p ell secBits' f (fun s hs => (hfl s hs).trans (by omega)) _ h,
    cost_ggmImpl_le p ell secBits' g⟩

end Impl

end Foundations.GGM
