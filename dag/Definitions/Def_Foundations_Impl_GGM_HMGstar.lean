import Definitions.Def_Foundations_Impl_GGM_LoopMachines
import Definitions.Def_Foundations_Impl_GGM_RedEnc

/-!
# The GGM handler machine (Theorem 4.10), part 1: the `G*` loop on a job word

The closed handler machine of the GGM reduction (`GGM.HandlerMachineSpec`,
`Def_Foundations_Impl_GGM_Handler`) answers a query from a value `v` of the table by
`G*(t, z)`. This file builds the machine computing that answer from a **job word**

  `jobW t z o = ⟨⟨pw, t⟩, z, t, o⟩`

(`pw` the parameter word of `G`, `t` the current label, `z` the path bits still to be read, `o`
the output slot): `gsM G = loopMachine G stepM finM jobBound K` (`MLoop.loopMachine` of
`Def_Foundations_MachineLoop`, one re-entered copy of `G`'s machine), `K = ℓ` rounds for `n ≥ 1`
(`K = 0` for `n = 0`). A round runs `G` on `⟨pw, t⟩`, then the fixed step `stepM` on
`⟨w, z, t, o⟩`: for `z = []` the job is unchanged; otherwise `t' = G_{z₀}(t)` and the job becomes
`jobW t' z[1 ..] t'`. `finM` outputs `o`. Since `t` is always a seed of `n` bits, every round runs
`G` on a valid input (so `stepM`'s inputs are bounded and it can be a fixed machine).

* `run_gsM`: on `jobW t z o` with `|t| = n`, `|z| ≤ ℓ` and `o = t` or (`z = []`, `o = []`), the
  output is `if z = [] then o else G*(t, z)`;
* `cost_gsM_le`: `cost ≤ loopC · cost(G)^6`;
* generic: the identity machine `idM B` (`run_idM`, `cost_idM_le`) and a polynomial bound on the
  constant `MLoop.loopC` (`loopC_le`).
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGMHM

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.Glue Foundations.PRGPar Foundations.Iterate
open Foundations.GGM

section Gstar

variable (p : PRG.Params) (ell : ℕ)

/-- **A job word**: `⟨⟨pw, t⟩, z, t, o⟩`. -/
def jobW (t z o : List Bool) : List Bool :=
  encodeTuple [encodeTuple [PRG.paramsWord p, t], z, t, o]

/-- The bound on the job words. -/
def jobBound : ℕ := 2 * (2 * (PRG.paramsWord p).length + 2 * p.seedLen + 2) + 2 * ell + 4 * p.seedLen + 8

/-- The bound on the inputs of the step. -/
def gstepBound : ℕ := 2 * (2 * p.outLen + 1) + 2 * ell + 4 * p.seedLen + 8

/-- The step: from `⟨w, z, t, o⟩`. -/
noncomputable def gstepF (y : List Bool) : List Bool :=
  let w := (decL y).getD 0 []
  let z := (decL y).getD 1 []
  let t := (decL y).getD 2 []
  let o := (decL y).getD 3 []
  if z = [] then jobW p t [] o
  else jobW p (halfW p.seedLen (z.headD false) (StreamCipher.dec1 w)) z.tail
    (halfW p.seedLen (z.headD false) (StreamCipher.dec1 w))

/-- The fixed machine of the step. -/
noncomputable def gstepM : Machine := fixM (gstepBound p ell) (gstepF p) []

/-- The output: `o`. -/
noncomputable def gfinF (y : List Bool) : List Bool := (decL y).getD 3 []

/-- The fixed machine of the output. -/
noncomputable def gfinM : Machine := fixM (jobBound p ell) gfinF []

/-- The number of rounds. -/
def gK : ℕ := if p.seedLen = 0 then 0 else ell

/-- **The `G*` machine on job words.** -/
noncomputable def gsM (G : Machine) : Machine :=
  MLoop.loopMachine G (gstepM p ell) (gfinM p ell) (jobBound p ell) (gK p ell)

theorem length_jobW (t z o : List Bool) :
    (jobW p t z o).length = (2 * (2 * (PRG.paramsWord p).length + 2 * t.length + 2) + 1) +
      (2 * z.length + 1) + (2 * t.length + 1) + (2 * o.length + 1) := by
  rw [jobW, GGM.length_encodeTuple']
  simp [GGM.length_encodeTuple']
  ring

theorem length_jobW_le (t z o : List Bool) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o.length ≤ p.seedLen) : (jobW p t z o).length ≤ jobBound p ell := by
  rw [length_jobW, ht, jobBound]; omega

/-- The result of a job. -/
def jres (n : ℕ) (f : List Bool → List Bool) (t z o : List Bool) : List Bool :=
  if z = [] then o else gstar n f t z

variable (g : Impl PRG.sig) (f : List Bool → List Bool)

/-- One round. -/
noncomputable def groundLaw (G : Machine) (x : List Bool) : PMF (List Bool) :=
  (G.run ((decL x).getD 0 [])).bind fun w =>
    (gstepM p ell).run (MultiTapeTM.frame w ++ encodeTuple ((decL x).drop 1))

/-- The job after one round. -/
def gnext (f : List Bool → List Bool) (t z o : List Bool) : List Bool :=
  if z = [] then jobW p t [] o
  else jobW p (halfW p.seedLen (z.headD false) (f t)) z.tail (halfW p.seedLen (z.headD false) (f t))

theorem groundLaw_jobW (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL0 : 0 < p.outLen)
    (t z o : List Bool) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o.length ≤ p.seedLen) :
    groundLaw p ell (g.machine PRG.Alg.gen) (jobW p t z o) = PMF.pure (gnext p f t z o) := by
  unfold groundLaw
  simp only [jobW, decL_encodeTuple, List.getD_cons_zero, List.drop_one, List.tail_cons]
  rw [show PMF.pure (gnext p f t z o) = ((g.machine PRG.Alg.gen).run
      (encodeTuple [PRG.paramsWord p, t])).bind (fun _ => PMF.pure (gnext p f t z o)) from
      (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := PRGPar.out_g p g f hf hfl hL0 t ht w hw
  rw [show MultiTapeTM.frame w ++ encodeTuple [z, t, o] = encodeTuple [w, z, t, o] from rfl,
    gstepM, run_fixM_of_le _ _ ?_]
  · congr 1
    simp only [gstepF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ, gnext]
    rw [hw', ← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
  · rw [GGM.length_encodeTuple', hw']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tape.Prog.length_frame,
      hfl _ ht, ht, gstepBound]
    omega

/-- **The law of the `G*` machine.** -/
theorem run_gsM (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    (hn : p.outLen = p.seedLen + p.seedLen)
    (t z o : List Bool) (ht : t.length = p.seedLen) (hz : z.length ≤ ell)
    (ho : o = t ∨ (z = [] ∧ o = [])) :
    (gsM p ell (g.machine PRG.Alg.gen)).run (jobW p t z o) =
      PMF.pure (jres p.seedLen f t z o) := by
  set G := g.machine PRG.Alg.gen
  have hfl' : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen :=
    fun s hs => (hfl s hs).trans hn
  have hol : o.length ≤ p.seedLen := by rcases ho with rfl | ⟨-, rfl⟩ <;> simp [ht]
  by_cases h0 : p.seedLen = 0
  · -- no round
    have hK : gK p ell = 0 := by simp [gK, h0]
    have hrun := MLoop.run_loopMachine (M := G) (R := gstepM p ell) (Q := gfinM p ell)
      (fun x => PMF.pure x) (fun j y => j = 0 ∧ y = jobW p t z o)
      (fun j y hy => by simp at hy) (fun j y hy => by simp at hy) (jobBound p ell) 0 _ ⟨rfl, rfl⟩
      (length_jobW_le p ell t z o ht hz hol)
    unfold gsM
    rw [hK, hrun]
    simp only [kpow, PMF.pure_bind]
    rw [gfinM, run_fixM_of_le _ _ (length_jobW_le p ell t z o ht hz hol)]
    simp only [gfinF, jobW, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero]
    congr 1
    unfold jres
    split_ifs with hz0
    · rfl
    · have hl := length_gstar p.seedLen f hfl' z t ht
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
      rcases ho with rfl | ⟨h, -⟩
      · rw [ht0]
        exact (List.length_eq_zero_iff.mp (by rw [ht0] at hl; omega)).symm
      · exact absurd h hz0
  · have hL0 : 0 < p.outLen := by omega
    have hK : gK p ell = ell := by simp [gK, h0]
    set R0 := jres p.seedLen f t z o
    let Inv : ℕ → List Bool → Prop := fun j y =>
      ∃ t z o, t.length = p.seedLen ∧ z.length ≤ j ∧ j ≤ ell ∧
        (o = t ∨ (z = [] ∧ o = [])) ∧ y = jobW p t z o ∧ jres p.seedLen f t z o = R0
    have hround : ∀ j y, Inv (j + 1) y → ∃ u rest, y = MultiTapeTM.frame u ++ rest ∧
        ((G.run u).bind fun w => (gstepM p ell).run (MultiTapeTM.frame w ++ rest)) =
          groundLaw p ell G y := by
      rintro j y ⟨t, z, o, -, -, -, -, rfl, -⟩
      refine ⟨encodeTuple [PRG.paramsWord p, t], encodeTuple [z, t, o], ?_, ?_⟩
      · rw [jobW, Tape.Prog.encodeTuple_cons]
      · simp [groundLaw, jobW, decL_encodeTuple]
    have hstep : ∀ j t z o, t.length = p.seedLen → z.length ≤ j + 1 → j + 1 ≤ ell →
        (o = t ∨ (z = [] ∧ o = [])) → jres p.seedLen f t z o = R0 →
        groundLaw p ell G (jobW p t z o) = PMF.pure (gnext p f t z o) ∧
          Inv j (gnext p f t z o) := by
      intro j t z o ht hz hj ho hR
      have hol : o.length ≤ p.seedLen := by rcases ho with rfl | ⟨-, rfl⟩ <;> simp [ht]
      refine ⟨groundLaw_jobW p ell g f hf hfl hL0 t z o ht (by omega) hol, ?_⟩
      unfold gnext
      split_ifs with hz0
      · subst hz0
        exact ⟨t, [], o, ht, by simp, by omega, ho, rfl, hR⟩
      · obtain ⟨a, z', rfl⟩ : ∃ a z', z = a :: z' := by
          cases z with
          | nil => exact absurd rfl hz0
          | cons a z' => exact ⟨a, z', rfl⟩
        refine ⟨_, z', _, length_halfW _ _ _ (hfl' t ht), by simp at hz; omega, by omega,
          Or.inl rfl, rfl, ?_⟩
        rw [← hR]
        unfold jres
        simp only [List.headD_cons, List.tail_cons, reduceCtorEq, if_false]
        split_ifs with hz'
        · subst hz'; rfl
        · rfl
    have hinv : ∀ j y, Inv (j + 1) y → ∀ w ∈ (groundLaw p ell G y).support, Inv j w := by
      rintro j y ⟨t, z, o, ht, hz, hj, ho, rfl, hR⟩ w hw
      obtain ⟨h1, h2⟩ := hstep j t z o ht hz hj ho hR
      rw [h1, PMF.support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact h2
    have hkp : ∀ j y, Inv j y → ∃ y', kpow (groundLaw p ell G) j y = PMF.pure y' ∧ Inv 0 y' := by
      intro j
      induction j with
      | zero => intro y hy; exact ⟨y, rfl, hy⟩
      | succ j ih =>
        rintro y ⟨t, z, o, ht, hz, hj, ho, rfl, hR⟩
        obtain ⟨h1, h2⟩ := hstep j t z o ht hz hj ho hR
        obtain ⟨y', hy', hI⟩ := ih _ h2
        refine ⟨y', ?_, hI⟩
        show (groundLaw p ell G _).bind _ = _
        rw [h1, PMF.pure_bind]
        exact hy'
    have h0' : Inv ell (jobW p t z o) := ⟨t, z, o, ht, hz, le_rfl, ho, rfl, rfl⟩
    obtain ⟨y', hy', t', z', o', ht', hz', -, ho', rfl, hR'⟩ := hkp ell _ h0'
    have hz0 : z' = [] := List.length_eq_zero_iff.mp (by omega)
    subst hz0
    have hol' : o'.length ≤ p.seedLen := by rcases ho' with rfl | ⟨-, rfl⟩ <;> simp [ht']
    unfold gsM
    rw [hK, MLoop.run_loopMachine (groundLaw p ell G) Inv hround hinv (jobBound p ell) ell _ h0'
      (length_jobW_le p ell t z o ht hz hol), hy', PMF.pure_bind, gfinM,
      run_fixM_of_le _ _ (length_jobW_le p ell t' [] o' ht' (Nat.zero_le _) hol')]
    simp only [gfinF, jobW, decL_encodeTuple, List.getD_cons_succ, List.getD_cons_zero]
    rw [← hR']
    simp [jres]

/-- **The cost of the `G*` machine.** -/
theorem cost_gsM_le (G : Machine) :
    (gsM p ell G).cost ≤ MLoop.loopC (gstepM p ell) (gfinM p ell) (jobBound p ell) (gK p ell) *
      G.cost ^ 6 :=
  MLoop.cost_loopMachine_le_pow G _ _ _ _

end Gstar

end Foundations.GGMHM
