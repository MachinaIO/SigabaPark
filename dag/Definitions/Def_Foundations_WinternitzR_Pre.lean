import Definitions.Def_Foundations_WinternitzR_Sim
import Definitions.Def_Foundations_Winternitz_Machines

/-!
# The preparation of the Winternitz reduction: sampling and the chain table

Boneh–Shoup (v0.6), proof of Theorem 14.4 (p. 592). After its query `1^1`, the reduction `B` of
`Def_Foundations_WinternitzR_Reduction` gets `y = f(x)` and runs the preparation `preW` on it:

1. `sampW` (a fixed randomized machine, `Glue.randM`): `t` fair coins give the position
   `j = jfix (val r mod N d)` (`jfix` sends every position to `0` when `N d = 0`, where the
   position does not matter, `Def_Foundations_WinternitzR_Reduction`), `N n` more coins the keys
   `xs ←R ({0,1}^n)^N`; it writes the initial state of the chain loop of
   `Def_Foundations_Winternitz_Chain` for the parameters `tp p` (`N (d + 1)` chains): the bases
   `bases (xs.set a y)` (entry `i (d + 1) + l` is the base of chain `i`), the counts
   `l = q mod (d + 1)`, and `aux = 1^j`;
2. the chain loop (`MLoop.loopMachine` with `N (d + 1) d` rounds re-entering `g`'s machine): the
   values `tableOf p f (xs.set a y)`, i.e. `f^{(l)}(baseᵢ)` for every chain and level;
3. `finW` (a fixed machine, `Glue.fixM`): the encoded simulation state
   `⟨advInput p (pkT j tbl), 1^j, ⟨tbl⟩, false⟩` (`pkT_eq`: the public key `simPk`).

`run_preW`: the law of `preW` is `j ← expSampler (N d) t`, `xs ←R ({0,1}^n)^N`, the state
`stOf p f xs y (jfix p j)`. `cost_preW_le`: `cost ≤ preC · cost(g)^6` (`cost_prep_loop_le`).
-/

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Foundations.WinternitzR

open SigabaNeo Cslib Foundations.Winternitz Foundations.Glue

variable (p : Params) (k t : ℕ)

/-- The position actually used: `j`, or `0` when there are no positions (`N d = 0`). -/
def jfix (j : ℕ) : ℕ := if p.chains * p.iters = 0 then 0 else j

theorem jfix_le (j : ℕ) (hj : p.chains * p.iters ≠ 0 → j < p.chains * p.iters) :
    jfix p j ≤ p.chains * p.iters := by
  unfold jfix
  split_ifs with h
  · omega
  · exact (hj h).le

/-- **The initial simulation state**: `A`'s input with the public key `simPk`, the position, the
chain table of the bases `xs.set a y`, nothing answered yet. -/
def stOf (f : List Bool → List Bool) (xs : List (List Bool)) (y : List Bool) (j : ℕ) :
    LamportR.St :=
  (advInput p (simPk p f j xs y), j, tableOf p f (baseW p xs y j), false)

/-- The sampling: `t` coins give the position, `N n` coins the keys; the initial chain state. -/
def sampWF (y w : List Bool) : List Bool :=
  stW (tp p) k (unary (jfix p (SigabaNeo.Lattices.Algo.val (w.take t) % (p.chains * p.iters))))
    (counts p) 0 (bases p (baseW p (Lamport.chunks p.len p.chains (w.drop t)) y
      (jfix p (SigabaNeo.Lattices.Algo.val (w.take t) % (p.chains * p.iters)))))

/-- The fixed randomized machine of the sampling. -/
noncomputable def sampW : Machine := randM p.len (t + p.chains * p.len) (sampWF p k t) []

/-- From the final chain state to the encoded simulation state. -/
noncomputable def finWF (z : List Bool) : List Bool :=
  LamportR.encSt (advInput p (pkT p ((decL ((decL z).getD 1 [])).getD 0 []).length
      (decL ((decL ((decL z).getD 1 [])).getD 3 []))),
    ((decL ((decL z).getD 1 [])).getD 0 []).length,
    decL ((decL ((decL z).getD 1 [])).getD 3 []), false)

/-- The fixed machine of the end of the preparation. -/
noncomputable def finW : Machine := fixM (stBound (tp p) k) (finWF p) []

/-- The number of rounds of the chain loop: `N (d + 1) d`. -/
def rounds : ℕ := (tp p).chains * (tp p).iters

/-- **The preparation**: the sampling, the chain loop, the simulation state. -/
noncomputable def preW (G : Machine) : Machine :=
  (sampW p k t).andThenLin
    (MLoop.loopMachine G (stepM (tp p) k) (finW p k) (stBound (tp p) k) (rounds p))

theorem good_tp (j : ℕ) (hj : j ≤ p.chains * p.iters) (zs : List (List Bool))
    (hw : ∀ z ∈ zs, z.length = p.len) (hzs : zs.length = p.chains) :
    Good (tp p) (unary j) (counts p) (bases p zs) := by
  refine ⟨?_, length_counts p, ?_, length_bases p zs, ?_⟩
  · rw [length_unary]
    have : p.chains * p.iters ≤ wordsLen (tp p) := by
      show p.chains * p.iters ≤ p.chains * (p.iters + 1) * (2 * p.len + 1)
      have h1 : p.chains * p.iters ≤ p.chains * (p.iters + 1) := Nat.mul_le_mul_left _ (by omega)
      exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    unfold auxBound
    omega
  · intro c hc
    simp only [counts, List.mem_map, List.mem_range] at hc
    obtain ⟨q, -, rfl⟩ := hc
    have := Nat.mod_lt q (show 0 < p.iters + 1 by omega)
    show _ ≤ p.iters
    omega
  · intro z hz
    simp only [bases, List.mem_map, List.mem_range] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    have : q / (p.iters + 1) < zs.length := by
      rw [hzs]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
    rw [List.getD_eq_getElem _ _ this]
    exact hw _ (List.getElem_mem _)

theorem finWF_stW (j : ℕ) (cs : List ℕ) (T : ℕ) (tbl : List (List Bool)) :
    finWF p (stW (tp p) k (unary j) cs T tbl) =
      LamportR.encSt (advInput p (pkT p j tbl), j, tbl, false) := by
  simp [finWF, stW, decL_encodeTuple, length_unary]

variable (g : Impl IterOneWay.sig) (f : List Bool → List Bool)

/-- **The law of the preparation.** -/
theorem run_preW (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (y : List Bool) (hy : y.length = p.len) :
    (preW p k t (g.machine IterOneWay.Alg.eval)).run y =
      (NumberKit.expSampler (p.chains * p.iters) t).bind fun j0 =>
        (Lamport.uniformWords p.len p.chains).map fun xs =>
          LamportR.encSt (stOf p f xs y (jfix p j0)) := by
  rw [preW, Machine.run_andThenLin, sampW, run_randM _ _ (le_of_eq hy),
    BitString.uniformList_add, PMF.bind_map, PMF.bind_bind]
  rw [← LamportR.bind_coins t (p.chains * p.iters)]
  apply Probability.PMF.bind_congr_on_support
  intro l hl
  have hlt := BitString.length_of_mem_support_uniformList hl
  simp only [Function.comp_apply, PMF.bind_map]
  set J := jfix p (SigabaNeo.Lattices.Algo.val l % (p.chains * p.iters)) with hJ
  have e : ∀ r, sampWF p k t y (l ++ r) =
      stW (tp p) k (unary J) (counts p) 0
        (bases p (baseW p (Lamport.chunks p.len p.chains r) y J)) := by
    intro r
    simp [sampWF, List.take_left' hlt, List.drop_left' hlt, hJ]
  simp only [Function.comp_def, e]
  rw [show (fun r => (MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM (tp p) k) (finW p k)
      (stBound (tp p) k) (rounds p)).run (stW (tp p) k (unary J) (counts p) 0
        (bases p (baseW p (Lamport.chunks p.len p.chains r) y J)))) =
      (fun xs => (MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM (tp p) k) (finW p k)
        (stBound (tp p) k) (rounds p)).run (stW (tp p) k (unary J) (counts p) 0
          (bases p (baseW p xs y J)))) ∘ Lamport.chunks p.len p.chains from rfl]
  rw [← PMF.bind_map, Lamport.uniformList_chunks, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hlen, hw⟩ := Lamport.mem_support_uniformWords hxs
  have hJle : J ≤ p.chains * p.iters := jfix_le p _ fun h => Nat.mod_lt _ (Nat.pos_of_ne_zero h)
  have hbw := words_baseW p xs y J hw hy
  have hbl : (baseW p xs y J).length = p.chains := by rw [length_baseW, hlen]
  have hG := good_tp p J hJle _ hbw hbl
  have hr := run_loop_st (tp p) k f g hf hfl hn (finW p k) _ _ _ hG
  simp only [Function.comp_apply]
  rw [show rounds p = (tp p).chains * (tp p).iters from rfl, hr]
  have hvals : sigVals f (bases p (baseW p xs y J)) (counts p) = tableOf p f (baseW p xs y J) := rfl
  rw [hvals, finW, run_fixM_of_le _ _ (length_stW_le (tp p) k _ _ _ _ _ hG le_rfl
      (length_tableOf p f _) (words_tableOf p f hfl _ hbw hbl)),
    finWF_stW, pkT_eq p f xs hlen]
  rfl

/-- The cost factor of the preparation, per unit of `cost(G)^6`. -/
noncomputable def preC : ℕ :=
  500000 * (sampW p k t).cost * MLoop.loopC (stepM (tp p) k) (finW p k) (stBound (tp p) k) (rounds p)

theorem cost_preW_le (G : Machine) : (preW p k t G).cost ≤ preC p k t * G.cost ^ 6 :=
  cost_prep_loop_le _ _ _ _ _ _

end Foundations.WinternitzR
