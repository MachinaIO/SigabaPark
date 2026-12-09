import Definitions.Def_Foundations_Impl_PRGParallel
import Definitions.Def_Foundations_PRF

/-!
# The GGM tree construction of a PRF from a length-doubling PRG (Theorem 4.10): laws and hybrids

Boneh–Shoup (v0.6), Section 4.6 (pp. 147–151): from a PRG `G` over `(S, S²)`, written
`G(s) = (G₀(s), G₁(s))`, the **tree construction** is the PRF `F` over `(S, {0,1}^ℓ, S)`,

  `F(s, x) := G*(s, x)`, `G*(t, a₁ … a_n) := for i ← 1 to n do t ← G_{aᵢ}(t); output t`.

**Theorem 4.10** (p. 148): if `G` is a secure PRG, `F` is a secure PRF; for every PRF adversary `A`
making at most `Q` queries there is a PRG adversary `B` with `PRFadv[A, F] = ℓ Q · PRGadv[B, G]`.

This file holds the laws of the construction and the **level hybrids** of the proof as eager
random functions; the lazy (table-based) oracles of the reduction are in
`Def_Foundations_Impl_GGM_Lazy`, the hybrid argument and the bound in bits in
`Def_Foundations_Impl_GGM_Hybrid`.

## Spaces

`S = {0,1}^n` (`n = p.seedLen`), and `G` is a PRG over `({0,1}^n, {0,1}^{2n})` (`p.outLen = 2n`),
computing a function `f` (`PRGPar.Computes`); `G₀(t)` is the first half of `f(t)` and `G₁(t)` the
second half (`halfW n b (f t)`). The PRF has `prfParams p ℓ λ' = (λ', n, ℓ, n)`: keys and outputs
of `n` bits, inputs of `ℓ` bits.

* `gstar n f t v`: `G*(t, v)`;
* `IsGGM p ℓ λ' f impl`: `F(k, x) = G*(k, x)` for every `k ∈ {0,1}^n`, `x ∈ {0,1}^ℓ`.

## Hybrids (proof of Theorem 4.10, p. 149)

Hybrid `j` (`0 ≤ j ≤ ℓ`): `R ←R Funs[{0,1}^j, S]`, and the query `x = u ‖ v` with `|u| = j` is
answered `G*(R(u), v)` (`hybOut … j`, an instance of `eagerOut` with the answer `ansS j`).

* `real_eq_hyb0`: Experiment 0 of Attack Game 4.2 against an `F` with the laws `IsGGM` is
  hybrid `0` (`Funs[{0,1}^0, S]` is `S`);
* `ideal_eq_hybEll`: Experiment 1 is hybrid `ℓ`;
* `pair_eq_hyb`: hybrid `j + 1` is the game where a *pair* `P(u) ←R S²` is drawn for each node `u`
  of level `j` and `x = u ‖ b ‖ v` is answered `G*(P(u)_b, v)` (`eagerOut … (n + n) (ansP j)`),
  by the bijection `pairEquiv : Funs[{0,1}^j, S²] ≃ Funs[{0,1}^{j+1}, S]`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo Cslib
open scoped ENNReal

/-! ### The construction -/

/-- The parameters of the PRF `F` with `λ'` bits: keys and outputs of `n = p.seedLen` bits,
inputs of `ℓ` bits. -/
def prfParams (p : PRG.Params) (ell secBits' : ℕ) : PRF.Params :=
  { secBits := secBits', keyLen := p.seedLen, inLen := ell, outLen := p.seedLen }

/-- `G_b` read on a word `w` of `2n` bits: its first half for `b = 0`, its second half for
`b = 1`. -/
def halfW (n : ℕ) (b : Bool) (w : List Bool) : List Bool := if b then w.drop n else w.take n

/-- **`G*(t, v)`**: `t ← G_{a}(t)` for the bits `a` of `v` in order. -/
def gstar (n : ℕ) (f : List Bool → List Bool) : List Bool → List Bool → List Bool
  | t, [] => t
  | t, a :: v => gstar n f (halfW n a (f t)) v

/-- **The laws of the tree construction**: `F(k, x) = G*(k, x)` for every key `k ∈ {0,1}^n` and
input `x ∈ {0,1}^ℓ`. -/
def IsGGM (p : PRG.Params) (ell secBits' : ℕ) (f : List Bool → List Bool) (impl : Impl PRF.sig) :
    Prop :=
  ∀ k x : List Bool, k.length = p.seedLen → x.length = ell →
    PRF.eval (prfParams p ell secBits') impl k x = PMF.pure (gstar p.seedLen f k x)

theorem length_halfW (n : ℕ) (b : Bool) (w : List Bool) (hw : w.length = n + n) :
    (halfW n b w).length = n := by
  unfold halfW
  split_ifs <;> simp [hw]

theorem length_gstar (n : ℕ) (f : List Bool → List Bool)
    (hfl : ∀ s : List Bool, s.length = n → (f s).length = n + n) :
    ∀ (v t : List Bool), t.length = n → (gstar n f t v).length = n
  | [], t, ht => ht
  | a :: v, t, ht => length_gstar n f hfl v _ (length_halfW n a _ (hfl t ht))

/-- `F` is well formed when `G` is. -/
theorem wellFormed_of_isGGM (p : PRG.Params) (ell secBits' : ℕ) (f : List Bool → List Bool)
    (hfl : ∀ s : List Bool, s.length = p.seedLen → (f s).length = p.seedLen + p.seedLen)
    (impl : Impl PRF.sig) (h : IsGGM p ell secBits' f impl) :
    PRF.WellFormed (prfParams p ell secBits') impl := by
  intro k x hk hx y hy
  rw [h k x hk hx, PMF.support_pure, Set.mem_singleton_iff] at hy
  rw [hy]
  exact length_gstar _ f hfl x k hk

/-! ### Eager oracles -/

/-- The oracle function of a table `R ∈ Funs[{0,1}^j, {0,1}^m]`: the query `x` is answered
`ans (R(x[0 .. j))) x`. -/
noncomputable def eagerG (j m : ℕ) (ans : List Bool → List Bool → List Bool) (R : PRF.Funs j m) :
    List Bool → PMF (List Bool) :=
  fun x => PMF.pure (ans (PRF.funWord (R (PRF.wordFun j (x.take j)))) x)

/-- The output law of `A` against the challenger answering `eagerG j m ans R` for
`R ←R Funs[{0,1}^j, {0,1}^m]`, on queries of `ℓ` bits. -/
noncomputable def eagerOut (ell j m : ℕ) (ans : List Bool → List Bool → List Bool) (A : Machine 1)
    (w0 : List Bool) : PMF (List Bool) :=
  (Probability.PMF.uniformOfFintype (PRF.Funs j m)).bind fun R =>
    (A.runWith (PRF.evalOracle ell (eagerG j m ans R)) w0 ()).map Prod.fst

/-- The answer of hybrid `j` from the label `t` of the node `x[0 .. j)`: `G*(t, x[j ..])`. -/
def ansS (n : ℕ) (f : List Bool → List Bool) (j : ℕ) (t x : List Bool) : List Bool :=
  gstar n f t (x.drop j)

/-- The answer from the pair `w` of the node `x[0 .. j)`: `G*(w_{x_j}, x[j + 1 ..])`. -/
def ansP (n : ℕ) (f : List Bool → List Bool) (j : ℕ) (w x : List Bool) : List Bool :=
  gstar n f (halfW n (x.getD j false) w) (x.drop (j + 1))

/-- **Hybrid `j`**: `R ←R Funs[{0,1}^j, S]`, `x = u ‖ v` answered `G*(R(u), v)`. -/
noncomputable def hybOut (n : ℕ) (f : List Bool → List Bool) (ell j : ℕ) (A : Machine 1)
    (w0 : List Bool) : PMF (List Bool) :=
  eagerOut ell j n (ansS n f j) A w0

/-- The challenger reads its function only on queries of `ℓ` bits. -/
theorem evalOracle_congr (ell : ℕ) {g g' : List Bool → PMF (List Bool)}
    (h : ∀ x : List Bool, x.length = ell → g x = g' x) :
    PRF.evalOracle ell g = PRF.evalOracle ell g' := by
  funext q s
  unfold PRF.evalOracle
  split_ifs with hq
  · rw [h _ hq]
  · rfl

/-- The output law of Attack Game 4.2. -/
theorem prfExp_map (pF : PRF.Params) (fLaw : PMF (List Bool → PMF (List Bool))) (A : Machine 1) :
    (PRF.prfExp pF fLaw A).map Prod.fst =
      fLaw.bind fun g => (A.runWith (PRF.evalOracle pF.inLen g) (PRF.paramsWord pF) ()).map
        Prod.fst := by
  rw [PRF.prfExp, PMF.map_bind]

/-! ### The extreme hybrids -/

section Extremes

variable (p : PRG.Params) (ell secBits' : ℕ) (f : List Bool → List Bool)

/-- **Experiment 0 is hybrid `0`.** -/
theorem real_eq_hyb0 (impl : Impl PRF.sig) (h : IsGGM p ell secBits' f impl) (A : Machine 1) :
    (PRF.prfExp (prfParams p ell secBits') (PRF.realFun (prfParams p ell secBits') impl) A).map
        Prod.fst =
      hybOut p.seedLen f ell 0 A (PRF.paramsWord (prfParams p ell secBits')) := by
  set pF := prfParams p ell secBits'
  rw [prfExp_map, PRF.realFun, PMF.bind_map, hybOut, eagerOut]
  have e : Probability.PMF.uniformOfFintype (PRF.Funs 0 p.seedLen) =
      (Probability.PMF.uniformOfFintype (Fin p.seedLen → Bool)).map
        (Equiv.funUnique (Fin 0 → Bool) (Fin p.seedLen → Bool)).symm :=
    (Probability.PMF.uniformOfFintype_map_equiv _).symm
  rw [e, PMF.bind_map]
  change (BitString.uniformList p.seedLen).bind _ = _
  rw [BitString.uniformList, PMF.bind_map]
  congr 1
  funext v
  simp only [Function.comp_apply]
  have hk : (List.ofFn v).length = p.seedLen := List.length_ofFn
  rw [evalOracle_congr pF.inLen (g := PRF.eval pF impl (List.ofFn v))
    (g' := eagerG 0 p.seedLen (ansS p.seedLen f 0)
    ((Equiv.funUnique (Fin 0 → Bool) (Fin p.seedLen → Bool)).symm v)) fun x hx => by
      rw [h _ x hk hx]
      simp [eagerG, ansS, PRF.funWord, Equiv.funUnique]]
  rfl

/-- **Experiment 1 is hybrid `ℓ`.** -/
theorem ideal_eq_hybEll (A : Machine 1) :
    (PRF.prfExp (prfParams p ell secBits') (PRF.idealFun (prfParams p ell secBits')) A).map
        Prod.fst =
      hybOut p.seedLen f ell ell A (PRF.paramsWord (prfParams p ell secBits')) := by
  rw [prfExp_map, PRF.idealFun, PMF.bind_map, hybOut, eagerOut]
  congr 1
  funext R
  simp only [Function.comp_apply]
  rw [evalOracle_congr (prfParams p ell secBits').inLen
    (g' := eagerG ell p.seedLen (ansS p.seedLen f ell) R) fun x hx => by
      have hx' : x.length = ell := hx
      simp [eagerG, ansS, PRF.applyFun, gstar, List.take_of_length_le (le_of_eq hx'),
        List.drop_of_length_le (le_of_eq hx')]
      rfl]
  rfl

end Extremes

/-! ### Pairs at level `j` are labels at level `j + 1` -/

section Pairs

/-- `(Fin j → Bool) × Bool ≃ (Fin (j + 1) → Bool)`: `(u, b) ↦ u ‖ b`. -/
def snocEq (j : ℕ) : (Fin j → Bool) × Bool ≃ (Fin (j + 1) → Bool) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Bool)

/-- **The bijection** `Funs[{0,1}^j, {0,1}^{n+n}] ≃ Funs[{0,1}^{j+1}, {0,1}^n]`:
`P ↦ (u ‖ b ↦ P(u)_b)`. -/
def pairEquiv (j n : ℕ) : PRF.Funs j (n + n) ≃ PRF.Funs (j + 1) n :=
  (Equiv.arrowCongr (Equiv.refl _)
      ((Fin.appendEquiv n n).symm.trans (Equiv.boolArrowEquivProd _).symm)).trans
    ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr (snocEq j) (Equiv.refl _)))

theorem snocEq_symm_snoc (j : ℕ) (u : Fin j → Bool) (b : Bool) :
    (snocEq j).symm (Fin.snoc u b) = (u, b) := by
  rw [Equiv.symm_apply_eq]
  simp [snocEq, Fin.snocEquiv]

theorem pairEquiv_apply (j n : ℕ) (P : PRF.Funs j (n + n)) (u : Fin j → Bool) (b : Bool) :
    PRF.funWord (pairEquiv j n P (Fin.snoc u b)) = halfW n b (PRF.funWord (P u)) := by
  have hP : P u = Fin.append (fun i => P u (Fin.castAdd n i)) (fun i => P u (Fin.natAdd n i)) := by
    have := (Fin.appendEquiv n n).apply_symm_apply (P u)
    rw [Fin.appendEquiv_symm_apply] at this
    funext i
    have h2 := congrFun this i
    simp only [Fin.appendEquiv_apply] at h2
    exact h2.symm
  simp only [pairEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, Equiv.curry_symm_apply, Function.uncurry, snocEq_symm_snoc, id]
  rw [hP]
  cases b <;> simp [halfW, PRF.funWord, List.ofFn_fin_append, Fin.appendEquiv_symm_apply]

/-- The node `x[0 .. j + 1)` is the node `x[0 .. j)` followed by the bit `x_j`. -/
theorem wordFun_take_succ (x : List Bool) (j : ℕ) (hj : j < x.length) :
    PRF.wordFun (j + 1) (x.take (j + 1)) = Fin.snoc (PRF.wordFun j (x.take j)) (x.getD j false) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [PRF.wordFun, List.getD_eq_getElem?_getD, List.getElem?_take]
  · simp [PRF.wordFun, List.getD_eq_getElem?_getD, List.getElem?_take, Fin.snoc_castSucc,
      show (i : ℕ) < j + 1 by omega, i.isLt]

variable (n : ℕ) (f : List Bool → List Bool)

/-- **Uniform pairs at level `j` are hybrid `j + 1`.** -/
theorem pair_eq_hyb (ell j : ℕ) (hj : j < ell) (A : Machine 1) (w0 : List Bool) :
    eagerOut ell j (n + n) (ansP n f j) A w0 = hybOut n f ell (j + 1) A w0 := by
  rw [hybOut, eagerOut, eagerOut,
    ← Probability.PMF.uniformOfFintype_map_equiv (pairEquiv j n), PMF.bind_map]
  congr 1
  funext P
  simp only [Function.comp_apply]
  rw [evalOracle_congr ell (g := eagerG j (n + n) (ansP n f j) P)
    (g' := eagerG (j + 1) n (ansS n f (j + 1)) (pairEquiv j n P)) fun x hx => by
      simp only [eagerG, ansS, ansP]
      rw [wordFun_take_succ x j (by omega), pairEquiv_apply]]

end Pairs

end Foundations.GGM
