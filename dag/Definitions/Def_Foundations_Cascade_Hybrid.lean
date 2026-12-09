import Definitions.Def_Foundations_Cascade_Couple

/-!
# The cascade (Theorem 6.4): the hybrids, the reduction law and the steps

Boneh–Shoup (v0.6), Section 6.4.2, Theorem 6.4 (p. 229) and its proof (adapted from the proof of
Theorem 4.11, pp. 151–152), for a function `F : K × X → K` with `K = {0,1}^κ`, `X = {0,1}^n`,
and the parameters `p = cascadeParams pF ℓ λ'` of the cascade `F*` over `(K, X^{≤ℓ}, K)`.

## The hybrids

* **Hybrid `j`** (`hyb j`, `0 ≤ j ≤ ℓ`): a query `xs` with `|xs| < j` gets a fresh uniform answer;
  a query with `|xs| ≥ j` is answered `F*(k_u, xs[j ..])`, where `k_u` is a uniform key of its node
  `u = xs[0 .. j)`, sampled when the node first appears (`nodeOut p j j …`). Hybrid `0` is
  Experiment 0 (`real_eq_hyb0`, a single node `[]` with the key `k`) and hybrid `ℓ` is Experiment 1
  (`ideal_eq_hyb`).
* **The mixed games** (`mix j i`): queries with `|xs| ≤ j` get fresh answers; a query with
  `|xs| > j` is answered `F*(V_u(xs[j]), xs[j + 1 ..])`, where `V_u : X → K` is the function of its
  node `u = xs[0 .. j)`: the `c`-th new node gets a uniform random function `V_u ←R Funs[X, K]` if
  `c < i` and `V_u = F(k_u, ·)` for a fresh key `k_u` otherwise (`selM i`).
  `mix j 0 = hyb j` (`mix_zero`: storing `F(k, ·)` is storing `k`, and exact queries get fresh
  answers, `nodeOut_exact`) and `mix j N = hyb (j + 1)` for `N ≥ A.time` (`mix_top`: the query
  bound `nodeOut_agree`, lazy sampling `nodeOut_eq_eager` at both levels, and
  `Funs[X^j, Funs[X, K]] ≃ Funs[X^{j+1}, K]`).

## The PRF adversary `B` (`ReductionLaw`)

`B` has the oracle `V` of Attack Game 4.2 for `F` (`V = F(k, ·)` or `V ←R Funs[X, K]`; in both
cases `V` maps `X` into `K`, and the law is only required for such oracles). It draws
the level `ω ← {0, …, 2^{t₁} − 1}` and the position `i ← {0, …, 2^{t₂} − 1}` with fair coins
(`NumberKit.expSampler`), and for `ω < ℓ` runs `A` against `mix ω i` with `V` planted at the
`i`-th new node (`selAt (selM i) i (pure V)`); for `ω ≥ ℓ` it runs `A` against fresh answers
(Experiment 1). It outputs what `A` outputs. `ReductionLaw`: for every deterministic oracle
`V : X → K`, the output law of `B` against `V` is `redLaw … V`.

* `real_step`: with `V = F(k, ·)`, `k ←R K`, `B` at `(ω, i)` plays `mix ω i`;
* `ideal_step`: with `V ←R Funs[X, K]`, `B` at `(ω, i)` plays `mix ω (i + 1)`
  (both by deferred sampling, `nodeOut_defer`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.Cascade

open SigabaNeo Cslib NMAC
open scoped ENNReal

section Hybrids

variable (pF : PRF.Params) (ell secBits' : ℕ) (F : List Bool → List Bool → List Bool)

/-- The parameters of the cascade. -/
abbrev cp : PrefixFreePRF.Params := cascadeParams pF ell secBits'

/-- The answer of hybrid `j` from the key `k` of the node of `xs`: `F*(k, xs[j ..])`. -/
def ansK (j : ℕ) (k : Fin pF.keyLen → Bool) (xs : List (List Bool)) : List Bool :=
  cascade F (PRF.funWord k) (xs.drop j)

/-- **Hybrid `j`.** -/
noncomputable def hyb (A : Machine 1) (j : ℕ) : PMF (List Bool) :=
  nodeOut (cp pF ell secBits') j j (fun _ => Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool)) (ansK pF F j) A

/-- The answer of the mixed game at level `j` from the function `V` of the node of `xs`:
`F*(V(xs[j]), xs[j + 1 ..])`. -/
def ansM (j : ℕ) (V : List Bool → List Bool) (xs : List (List Bool)) : List Bool :=
  cascade F (V (xs.getD j [])) (xs.drop (j + 1))

/-- The law of `F(k, ·)` for a uniform key. -/
noncomputable def keyLaw : PMF (List Bool → List Bool) := (uniformWord pF.keyLen).map F

/-- The word function of `R ∈ Funs[X, K]`. -/
def funOf (R : PRF.Funs pF.inLen pF.keyLen) : List Bool → List Bool :=
  fun a => PRF.funWord (R (PRF.wordFun pF.inLen a))

/-- The law of a uniform random function `X → K`. -/
noncomputable def funLaw : PMF (List Bool → List Bool) :=
  (Probability.PMF.uniformOfFintype (PRF.Funs pF.inLen pF.keyLen)).map (funOf pF)

/-- The node laws of `mix j i`: random functions before position `i`, `F(k, ·)` from `i` on. -/
noncomputable def selM (i : ℕ) : ℕ → PMF (List Bool → List Bool) :=
  fun c => if c < i then funLaw pF else keyLaw pF F

/-- **The mixed game** `mix j i`. -/
noncomputable def mix (A : Machine 1) (j i : ℕ) : PMF (List Bool) :=
  nodeOut (cp pF ell secBits') j (j + 1) (selM pF F i) (ansM F j) A

/-- The output law of Experiment 1 (fresh answers). -/
noncomputable def idealOut (A : Machine 1) : PMF (List Bool) :=
  (PrefixFreePRF.pfExp (cp pF ell secBits') (PrefixFreePRF.idealFun (cp pF ell secBits')) A).map
    Prod.fst

/-- `B`'s output law at the level `ω` and the position `i`, with the oracle `V`. -/
noncomputable def redOut (A : Machine 1) (ω i : ℕ) (V : List Bool → List Bool) : PMF (List Bool) :=
  if ω < ell then
    nodeOut (cp pF ell secBits') ω (ω + 1) (selAt (selM pF F i) i (PMF.pure V)) (ansM F ω) A
  else idealOut pF ell secBits' A

/-- **The law of `B`** with the oracle `V`. -/
noncomputable def redLaw (t1 t2 : ℕ) (A : Machine 1) (V : List Bool → List Bool) :
    PMF (List Bool) :=
  (NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
    (NumberKit.expSampler (2 ^ t2) t2).bind fun i => redOut pF ell secBits' F A ω i V

/-- **The reduction law**: against every deterministic oracle `V`, `B` has the law `redLaw`. -/
def ReductionLaw (t1 t2 : ℕ) (A B : Machine 1) : Prop :=
  ∀ V : List Bool → List Bool, (∀ x : List Bool, x.length = pF.inLen → (V x).length = pF.keyLen) →
    (B.runWith (PRF.evalOracle pF.inLen fun x => PMF.pure (V x)) (PRF.paramsWord pF) ()).map
      Prod.fst = redLaw pF ell secBits' F t1 t2 A V

/-! ### The steps -/

variable (A : Machine 1)

theorem selAt_real (i : ℕ) : selAt (selM pF F i) i (keyLaw pF F) = selM pF F i := by
  funext c
  unfold selAt selM
  by_cases h : c = i
  · subst h; simp
  · rw [if_neg h]

theorem selAt_ideal (i : ℕ) : selAt (selM pF F i) i (funLaw pF) = selM pF F (i + 1) := by
  funext c
  unfold selAt selM
  by_cases h : c = i
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : c < i
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- **`B` in Experiment 0** at `(ω, i)`, `ω < ℓ`, plays `mix ω i`. -/
theorem real_step (ω i : ℕ) (hω : ω < ell) :
    (uniformWord pF.keyLen).bind (fun k => redOut pF ell secBits' F A ω i (F k)) =
      mix pF ell secBits' F A ω i := by
  have h := nodeOut_defer (m := ω) (t := ω + 1) (base := selM pF F i) (i := i) (ans := ansM F ω)
    (p := cp pF ell secBits') (D := keyLaw pF F) (A := A)
  rw [selAt_real, keyLaw, PMF.bind_map] at h
  unfold redOut mix
  simp only [if_pos hω]
  exact h

/-- **`B` in Experiment 1** at `(ω, i)`, `ω < ℓ`, plays `mix ω (i + 1)`. -/
theorem ideal_step (ω i : ℕ) (hω : ω < ell) :
    (Probability.PMF.uniformOfFintype (PRF.Funs pF.inLen pF.keyLen)).bind
        (fun R => redOut pF ell secBits' F A ω i (funOf pF R)) =
      mix pF ell secBits' F A ω (i + 1) := by
  have h := nodeOut_defer (m := ω) (t := ω + 1) (base := selM pF F i) (i := i) (ans := ansM F ω)
    (p := cp pF ell secBits') (D := funLaw pF) (A := A)
  rw [selAt_ideal, funLaw, PMF.bind_map] at h
  unfold redOut mix
  simp only [if_pos hω]
  exact h

theorem keyLaw_eq : keyLaw pF F =
    (Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool)).map fun k => F (PRF.funWord k) := by
  unfold keyLaw
  change (BitString.uniformList pF.keyLen).map F = _
  rw [BitString.uniformList, PMF.map_comp]
  rfl

theorem ansK_exact (j : ℕ) (k : Fin pF.keyLen → Bool) (xs : List (List Bool)) (h : xs.length = j) :
    ansK pF F j k xs = PRF.funWord k := by
  unfold ansK
  rw [List.drop_eq_nil_of_le (by omega), cascade_nil]

/-- **`mix j 0` is hybrid `j`.** -/
theorem mix_zero (j : ℕ) : mix pF ell secBits' F A j 0 = hyb pF ell secBits' F A j := by
  unfold mix hyb
  have hs : selM pF F 0 = fun c => (Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool)).map fun k => F (PRF.funWord k) := by
    funext c; simp [selM, keyLaw_eq]
  rw [hs, nodeOut_map (cp pF ell secBits') j (j + 1) (fun _ => Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool)) (fun k => F (PRF.funWord k))
    (ansM F j) (ansK pF F j) (by
      intro k xs hxs
      unfold ansM ansK
      rw [show xs.drop j = xs[j]'(by omega) :: xs.drop (j + 1) from
        List.drop_eq_getElem_cons (by omega), cascade_cons, List.getD_eq_getElem _ _ (by omega)])]
  exact (nodeOut_exact (cp pF ell secBits') j (ansK pF F j) (ansK_exact pF F j) A).symm

/-- The answer at level `j` from a random function on the node. -/
def ansR (j : ℕ) (R : PRF.Funs pF.inLen pF.keyLen) (xs : List (List Bool)) : List Bool :=
  cascade F (PRF.funWord (R (PRF.wordFun pF.inLen (xs.getD j [])))) (xs.drop (j + 1))

/-- **`mix j N` is hybrid `j + 1`** for `N ≥ A.time`. -/
theorem mix_top (j N : ℕ) (hN : A.time ≤ N) :
    mix pF ell secBits' F A j N = hyb pF ell secBits' F A (j + 1) := by
  unfold mix hyb
  rw [nodeOut_agree (cp pF ell secBits') j (j + 1) (ansM F j) (selM pF F N)
    (fun c => (Probability.PMF.uniformOfFintype (PRF.Funs pF.inLen pF.keyLen)).map (funOf pF)) N
    (fun c hc => by simp [selM, hc, funLaw]) A hN]
  rw [nodeOut_map (cp pF ell secBits') j (j + 1) _ (funOf pF) (ansM F j) (ansR pF F j)
    (fun R xs _ => rfl)]
  rw [nodeOut_eq_eager (m := j) (t := j + 1) (ans := ansR pF F j) (p := cp pF ell secBits')
      (hm := by omega),
    nodeOut_eq_eager (m := j + 1) (t := j + 1) (ans := ansK pF F (j + 1))
      (p := cp pF ell secBits') (hm := le_rfl)]
  unfold eagerOut
  have e := Probability.PMF.uniformOfFintype_map_equiv
    (levelE j (cp pF ell secBits').blockLen (Fin pF.keyLen → Bool))
  refine Eq.trans (congrArg (fun μ => PMF.bind μ _) e.symm) ?_
  refine (PMF.bind_map _ _ _).trans ?_
  refine congrArg (PMF.bind _) ?_
  funext K
  have hpf : PrefixFreePRF.pfOracle (cp pF ell secBits')
      (eagerG (cp pF ell secBits').outLen j (cp pF ell secBits').blockLen (j + 1) (ansR pF F j)
        (levelE j (cp pF ell secBits').blockLen (Fin pF.keyLen → Bool) K)) =
      PrefixFreePRF.pfOracle (cp pF ell secBits')
        (eagerG (cp pF ell secBits').outLen (j + 1) (cp pF ell secBits').blockLen (j + 1)
          (ansK pF F (j + 1)) K) := pfOracle_congr _ (fun xs hxs => by
      unfold eagerG
      split_ifs with hl
      · rfl
      · congr 1
        unfold ansR ansK
        have h1 := levelE_apply j (cp pF ell secBits').blockLen (Fin pF.keyLen → Bool) K
          (nd j _ (xs.take j)) (PRF.wordFun (cp pF ell secBits').blockLen (xs.getD j []))
        rw [nd_take_succ j _ xs (by omega), ← h1]
        rfl)
  exact congrArg (fun O => (A.runWith O (PrefixFreePRF.paramsWord (cp pF ell secBits')) []).map
    Prod.fst) hpf

/-- **Hybrid `0` is Experiment 0.** -/
theorem real_eq_hyb0 (impl : Impl PRF.sig) (h : IsCascade pF ell secBits' F impl) :
    (PrefixFreePRF.pfExp (cp pF ell secBits') (PrefixFreePRF.realFun (cp pF ell secBits') impl)
      A).map Prod.fst = hyb pF ell secBits' F A 0 := by
  unfold hyb
  rw [nodeOut_eq_eager (m := 0) (t := 0) (ans := ansK pF F 0) (p := cp pF ell secBits')
    (hm := le_rfl)]
  unfold eagerOut PrefixFreePRF.pfExp PrefixFreePRF.realFun
  rw [PMF.map_bind, PMF.bind_map]
  have e : Probability.PMF.uniformOfFintype
      ((Fin 0 → Fin (cp pF ell secBits').blockLen → Bool) → Fin pF.keyLen → Bool) =
      (Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool)).map
        (Equiv.funUnique (Fin 0 → Fin (cp pF ell secBits').blockLen → Bool)
          (Fin pF.keyLen → Bool)).symm :=
    (Probability.PMF.uniformOfFintype_map_equiv _).symm
  rw [e, PMF.bind_map]
  change (BitString.uniformList pF.keyLen).bind _ = _
  rw [BitString.uniformList, PMF.bind_map]
  refine congrArg (PMF.bind _) ?_
  funext k
  simp only [Function.comp_apply]
  rw [pfOracle_congr (cp pF ell secBits') (g := PrefixFreePRF.eval _ impl (List.ofFn k))
    (g' := eagerG _ 0 _ 0 (ansK pF F 0) ((Equiv.funUnique _ _).symm k)) (fun xs hxs => by
      rw [h _ xs (by simp) hxs]
      unfold eagerG ansK
      simp [PRF.funWord, Equiv.funUnique])]

theorem ideal_eq_hyb : idealOut pF ell secBits' A = hyb pF ell secBits' F A ell := by
  unfold hyb
  refine Eq.trans ?_ (nodeOut_exact (cp pF ell secBits') ell (ansK pF F ell)
    (ansK_exact pF F ell) A).symm
  unfold idealOut nodeOut PrefixFreePRF.pfExp PrefixFreePRF.idealFun
  rw [PMF.pure_bind]
  have h := pfW_rep (cp pF ell secBits') (nodeI (cp pF ell secBits').outLen ell (ell + 1) (fun _ => Probability.PMF.uniformOfFintype (Fin pF.keyLen → Bool))
    (ansK pF F ell)) (fun xs (s : Unit) => (uniformWord pF.keyLen).map fun y => (y, s))
    (fun _ _ => ()) (fun _ => True) (by intros; trivial)
    (by
      intro st T xs _ hacc _
      unfold nodeI
      rw [if_pos (by have := hacc.2.1.1; simp [cp, cascadeParams] at this; omega), PMF.map_comp]
      rfl)
    A (PrefixFreePRF.paramsWord (cp pF ell secBits')) [] [] trivial
  exact (h.trans (pfW_unit (cp pF ell secBits') (fun _ _ => uniformWord pF.keyLen) A _ [] ())).symm

end Hybrids

end Foundations.Cascade
