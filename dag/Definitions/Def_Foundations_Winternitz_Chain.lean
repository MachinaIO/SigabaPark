import Definitions.Def_Foundations_Lamport_LoopMachines
import Definitions.Def_Foundations_Impl_Winternitz

/-!
# Winternitz hash chains with one re-entered copy of `f`'s machine

Boneh–Shoup (v0.6), Section 14.3: every algorithm of the Winternitz scheme computes, for `N`
words `x₀, …, x_{N−1}` of `n` bits and counts `c₀, …, c_{N−1} ≤ d`, the chain values
`f^{(cᵢ)}(xᵢ)` (`G`: `cᵢ = d`; `S`: `cᵢ = P(m)ᵢ`; `V`: `cᵢ = d − P(m)ᵢ`). This file computes them
with the **loop machine** of `Def_Foundations_MachineLoop` (`MLoop.loopMachine g stepM Fin`), as
`Def_Foundations_Lamport_LoopMachines` does for Lamport, in exactly `N d` rounds: round
`t = i d + r` (`r < d`) calls `g` on the current value of chain `i` and keeps the result iff
`r < cᵢ` (a call with `r ≥ cᵢ` is a dummy call), so the number of calls does not depend on the
counts.

* A **state** is `stW aux cs t vals = ⟨⟨pwF, vals_{⌊t/d⌋}⟩, ⟨aux, ⟨1^{c₀}, …⟩, 1^t, ⟨vals⟩⟩⟩`
  (the next call of `g` first, the data carried along second).
* After `t` rounds the values are `prog xs cs t`, entry `q` being
  `f^{(min(c_q, t − q d))}(x_q)` (`prog_zero`, `prog_succ`, `prog_full`:
  `prog xs cs (N d) = sigVals f xs cs`).
* `stepM`, the fixed machine of a round's bookkeeping (`stepF`), depends only on
  `λ, k, n, d, v, N` (`Glue.fixM`).
* **`run_loop_st`**: the loop of `N d` rounds from `stW aux cs 0 xs` ends in
  `stW aux cs (N d) (sigVals f xs cs)` (for `n ≥ 1`, `f` computed by `g`, length-preserving).
-/

set_option linter.deprecated false

namespace Foundations.Winternitz

open SigabaNeo Cslib Turing Glue Foundations.Iterate

section Chain

variable (p : Params) (k : ℕ)

/-- The encoded parameters of `f`. -/
def owPw : List Bool := IterOneWay.paramsWord (owParams k p)

/-- The encoded parameters of the signature scheme. -/
def sigPw : List Bool := Signature.paramsWord (sigParams p)

/-- **The chain values after `t` rounds**: entry `q` is `f^{(min(c_q, t − q d))}(x_q)`. -/
def prog (f : List Bool → List Bool) (xs : List (List Bool)) (cs : List ℕ) (t : ℕ) :
    List (List Bool) :=
  (List.range p.chains).map fun q => f^[min (cs.getD q 0) (t - q * p.iters)] (xs.getD q [])

/-- **A state**: the next call `⟨pwF, vals_{⌊t/d⌋}⟩` first, then `⟨aux, ⟨1^{cᵢ}⟩, 1^t, ⟨vals⟩⟩`. -/
def stW (aux : List Bool) (cs : List ℕ) (t : ℕ) (vals : List (List Bool)) : List Bool :=
  encodeTuple [encodeTuple [owPw p k, vals.getD (t / p.iters) []],
    encodeTuple [aux, encodeTuple (cs.map unary), unary t, encodeTuple vals]]

/-- The length of `N` encoded words of `n` bits. -/
def wordsLen : ℕ := p.chains * (2 * p.len + 1)

/-- The bound on the inputs of `V`. -/
def prepVBound : ℕ := 2 * (sigPw p).length + 4 * wordsLen p + 2 * p.msgLen + 4

/-- The bound on `aux`. -/
def auxBound : ℕ := 2 * prepVBound p + 2 * wordsLen p + 8

/-- The bound on the carried data. -/
def restBound : ℕ :=
  2 * auxBound p + 2 * (p.chains * (2 * p.iters + 1)) + 2 * (p.chains * p.iters) +
    2 * wordsLen p + 4

/-- The bound on the states. -/
def stBound : ℕ := 2 * (2 * (owPw p k).length + 2 * p.len + 2) + 2 * restBound p + 2

/-- The bound on the inputs of the step. -/
def stepBound : ℕ := 2 * (2 * p.len + 1) + 2 * restBound p + 2

/-- **The bookkeeping of a round**: from `⟨w, ⟨aux, ⟨1^{cᵢ}⟩, 1^t, ⟨vals⟩⟩⟩`, keep `dec1 w` as the
value of chain `i = ⌊t/d⌋` iff `t mod d < cᵢ`, and advance `t`. -/
noncomputable def stepF (y : List Bool) : List Bool :=
  stW p k ((decL ((decL y).getD 1 [])).getD 0 [])
    ((decL ((decL ((decL y).getD 1 [])).getD 1 [])).map List.length)
    (((decL ((decL y).getD 1 [])).getD 2 []).length + 1)
    (if ((decL ((decL y).getD 1 [])).getD 2 []).length % p.iters <
        ((decL ((decL ((decL y).getD 1 [])).getD 1 [])).map List.length).getD
          (((decL ((decL y).getD 1 [])).getD 2 []).length / p.iters) 0 then
      (decL ((decL ((decL y).getD 1 [])).getD 3 [])).set
        (((decL ((decL y).getD 1 [])).getD 2 []).length / p.iters)
        (StreamCipher.dec1 ((decL y).getD 0 []))
    else decL ((decL ((decL y).getD 1 [])).getD 3 []))

/-- The fixed machine of the step. -/
noncomputable def stepM : Machine := fixM (stepBound p) (stepF p k) []

/-- **A round**: one call of `G` on the first word of a state, then the step. -/
noncomputable def block (G : Machine) : Machine :=
  (Carry.onFirst G (stBound p k)).andThenLin (stepM p k)

/-- The data of a state are well formed. -/
structure Good (aux : List Bool) (cs : List ℕ) (xs : List (List Bool)) : Prop where
  aux : aux.length ≤ auxBound p
  csLen : cs.length = p.chains
  csLe : ∀ c ∈ cs, c ≤ p.iters
  xsLen : xs.length = p.chains
  words : ∀ x ∈ xs, x.length = p.len

theorem length_unary (t : ℕ) : (unary t).length = t := by simp [unary]

theorem map_length_unary (cs : List ℕ) : (cs.map unary).map List.length = cs := by
  simp [List.map_map, Function.comp_def, length_unary]

theorem length_rest_le (aux : List Bool) (cs : List ℕ) (xs : List (List Bool)) (t : ℕ)
    (vals : List (List Bool)) (hG : Good p aux cs xs) (ht : t ≤ p.chains * p.iters)
    (hv : vals.length = p.chains) (hw : ∀ x ∈ vals, x.length = p.len) :
    (encodeTuple [aux, encodeTuple (cs.map unary), unary t, encodeTuple vals]).length ≤
      restBound p := by
  have h1 := length_encodeTuple_le (cs.map unary) p.iters (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    rw [length_unary]; exact hG.csLe c hc)
  have h2 := length_encodeTuple_eq vals p.len hw
  rw [PRFMAC.length_four, length_unary, h2, hv]
  rw [List.length_map, hG.csLen] at h1
  have h3 := hG.aux
  unfold restBound wordsLen
  omega

theorem length_stW_le (aux : List Bool) (cs : List ℕ) (xs : List (List Bool)) (t : ℕ)
    (vals : List (List Bool)) (hG : Good p aux cs xs) (ht : t ≤ p.chains * p.iters)
    (hv : vals.length = p.chains) (hw : ∀ x ∈ vals, x.length = p.len) :
    (stW p k aux cs t vals).length ≤ stBound p k := by
  have hr := length_rest_le p aux cs xs t vals hG ht hv hw
  have hx : (vals.getD (t / p.iters) []).length ≤ p.len := by
    by_cases h : t / p.iters < vals.length
    · rw [List.getD_eq_getElem _ _ h]; exact (hw _ (List.getElem_mem h)).le
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [stW, PRFMAC.length_two, PRFMAC.length_two, stBound]
  omega

/-- The run of a round on a state word `⟨u, r⟩`. -/
theorem run_block (G : Machine) (u r : List Bool)
    (hlen : (encodeTuple [u, r]).length ≤ stBound p k) :
    (block p k G).run (encodeTuple [u, r]) =
      (G.run u).bind (fun w => (stepM p k).run (encodeTuple [w, r])) := by
  rw [block, Machine.run_andThenLin, encodeTuple_two u r,
    Carry.run_onFirst _ _ _ _ (by rwa [← encodeTuple_two]), PMF.bind_map]
  rfl

/-! ### The chain values -/

variable (f : List Bool → List Bool)

theorem length_prog (xs : List (List Bool)) (cs : List ℕ) (t : ℕ) :
    (prog p f xs cs t).length = p.chains := by simp [prog]

theorem getD_prog (xs : List (List Bool)) (cs : List ℕ) (t : ℕ) {q : ℕ} (hq : q < p.chains) :
    (prog p f xs cs t).getD q [] = f^[min (cs.getD q 0) (t - q * p.iters)] (xs.getD q []) := by
  unfold prog
  rw [List.getD_eq_getElem _ _ (by simpa using hq)]
  simp

theorem words_prog (hfl : LenPres p.len f) (xs : List (List Bool)) (cs : List ℕ)
    (hxs : xs.length = p.chains) (hw : ∀ x ∈ xs, x.length = p.len) (t : ℕ) :
    ∀ y ∈ prog p f xs cs t, y.length = p.len := by
  intro y hy
  unfold prog at hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  have hq' : q < xs.length := hxs ▸ hq
  refine iterate_len hfl _ _ ?_
  rw [List.getD_eq_getElem _ _ hq']
  exact hw _ (List.getElem_mem hq')

theorem prog_zero (xs : List (List Bool)) (cs : List ℕ) (hxs : xs.length = p.chains) :
    prog p f xs cs 0 = xs := by
  refine List.ext_getElem (by rw [length_prog, hxs]) fun q h1 h2 => ?_
  have hq : q < p.chains := by rwa [length_prog] at h1
  have := getD_prog p f xs cs 0 hq
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  rw [this]
  simp

/-- After `N d` rounds the values are the chain values `f^{(c_q)}(x_q)`. -/
theorem prog_full (xs : List (List Bool)) (cs : List ℕ) (hcs : cs.length = p.chains)
    (hle : ∀ c ∈ cs, c ≤ p.iters) :
    prog p f xs cs (p.chains * p.iters) = sigVals f xs cs := by
  refine List.ext_getElem (by rw [length_prog, length_sigVals, hcs]) fun q h1 h2 => ?_
  have hq : q < p.chains := by rwa [length_prog] at h1
  have e1 := getD_prog p f xs cs (p.chains * p.iters) hq
  have e2 := getD_sigVals f xs (s := cs) (i := q) (by omega)
  rw [List.getD_eq_getElem _ _ h1] at e1
  rw [List.getD_eq_getElem _ _ h2] at e2
  rw [e1, e2]
  have hc : cs.getD q 0 ≤ p.iters := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hle _ (List.getElem_mem _)
  have : (q + 1) * p.iters ≤ p.chains * p.iters := Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, one_mul] at this
  rw [min_eq_left (by omega)]

theorem getD_set_self {l : List (List Bool)} {i : ℕ} (a : List Bool) (h : i < l.length) :
    (l.set i a).getD i [] = a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem getD_set_ne (l : List (List Bool)) {i q : ℕ} (a : List Bool) (h : i ≠ q) :
    (l.set i a).getD q [] = l.getD q [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- The arithmetic of a round: the exponent of entry `q` grows by one iff `q = ⌊t/d⌋` and
`t mod d < c_q`. -/
theorem min_succ (d c t q : ℕ) (hd : 0 < d) (hc : c ≤ d) :
    min c (t + 1 - q * d) =
      if q = t / d ∧ t % d < c then min c (t - q * d) + 1 else min c (t - q * d) := by
  have htr : t = t / d * d + t % d := by
    have := Nat.div_add_mod t d
    rw [Nat.mul_comm] at this; omega
  have hr : t % d < d := Nat.mod_lt _ hd
  set i := t / d
  set r := t % d
  by_cases hq : q = i
  · subst hq
    have e1 : t + 1 - i * d = r + 1 := by omega
    have e2 : t - i * d = r := by omega
    rw [e1, e2]
    split_ifs with h
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
    · push Not at h
      have h' := h rfl
      rw [min_eq_left (by omega), min_eq_left (by omega)]
  · rw [if_neg (fun h => hq h.1)]
    rcases Nat.lt_or_gt_of_ne hq with h | h
    · have : (q + 1) * d ≤ i * d := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at this
      rw [min_eq_left (by omega), min_eq_left (by omega)]
    · have : (i + 1) * d ≤ q * d := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at this
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]

/-- **One round of the chain values.** -/
theorem prog_succ (xs : List (List Bool)) (cs : List ℕ) (hle : ∀ c ∈ cs, c ≤ p.iters) (t : ℕ)
    (ht : t < p.chains * p.iters) :
    prog p f xs cs (t + 1) =
      if t % p.iters < cs.getD (t / p.iters) 0 then
        (prog p f xs cs t).set (t / p.iters) (f ((prog p f xs cs t).getD (t / p.iters) []))
      else prog p f xs cs t := by
  have hd : 0 < p.iters := Nat.pos_of_ne_zero fun h => by simp [h] at ht
  have hi : t / p.iters < p.chains := chainOf_lt p ht
  have hle' : ∀ q, cs.getD q 0 ≤ p.iters := fun q => by
    by_cases hq : q < cs.length
    · rw [List.getD_eq_getElem _ _ hq]; exact hle _ (List.getElem_mem hq)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  apply List.ext_getElem (by split_ifs <;> simp [length_prog])
  intro q h1 h2
  rw [← List.getD_eq_getElem _ ([] : List Bool) h1, ← List.getD_eq_getElem _ ([] : List Bool) h2]
  have hq : q < p.chains := by rwa [length_prog] at h1
  rw [getD_prog p f xs cs (t + 1) hq, min_succ p.iters _ t q hd (hle' q)]
  have hil : t / p.iters < (prog p f xs cs t).length := by rw [length_prog]; exact hi
  by_cases h : t % p.iters < cs.getD (t / p.iters) 0
  · rw [if_pos h]
    by_cases hq' : q = t / p.iters
    · subst hq'
      rw [if_pos ⟨rfl, h⟩, getD_set_self _ hil, getD_prog p f xs cs t hi,
        Function.iterate_succ_apply']
    · rw [if_neg (fun hc => hq' hc.1), getD_set_ne _ _ (Ne.symm hq'), getD_prog p f xs cs t hq]
  · have hn : ¬(q = t / p.iters ∧ t % p.iters < cs.getD q 0) := fun hc => h (hc.1 ▸ hc.2)
    rw [if_neg h, if_neg hn, getD_prog p f xs cs t hq]

variable (g : Impl IterOneWay.sig)

/-- The output words of `g` on `x ∈ {0,1}^n`, for `n ≥ 1`: `frame (f x)`. -/
theorem out_g (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (x : List Bool) (hx : x.length = p.len) (w : List Bool)
    (hw : w ∈ ((g.machine IterOneWay.Alg.eval).run (encodeTuple [owPw p k, x])).support) :
    w = MultiTapeTM.frame (f x) := by
  have he : IterOneWay.eval (owParams k p) g x =
      ((g.machine IterOneWay.Alg.eval).run (encodeTuple [owPw p k, x])).map StreamCipher.dec1 :=
    out1_eq_map g IterOneWay.Alg.eval rfl _ _
  have hd : StreamCipher.dec1 w = f x := by
    have hm : StreamCipher.dec1 w ∈ (IterOneWay.eval (owParams k p) g x).support := by
      rw [he]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [hf x hx, PMF.support_pure] at hm
    exact hm
  rw [← hd]
  refine StreamCipher.frame_dec1 w ?_
  rw [hd]; intro h; have := hfl x hx; rw [h] at this; simp at this; omega

/-- **One round**: from the values after `t` rounds to the values after `t + 1` rounds. -/
theorem run_block_st (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (aux : List Bool) (cs : List ℕ) (xs : List (List Bool))
    (hG : Good p aux cs xs) (t : ℕ) (ht : t < p.chains * p.iters) :
    (block p k (g.machine IterOneWay.Alg.eval)).run (stW p k aux cs t (prog p f xs cs t)) =
      PMF.pure (stW p k aux cs (t + 1) (prog p f xs cs (t + 1))) := by
  have hvl := length_prog p f xs cs t
  have hvw := words_prog p f hfl xs cs hG.xsLen hG.words t
  have hi : t / p.iters < p.chains := chainOf_lt p ht
  have hcur : ((prog p f xs cs t).getD (t / p.iters) []).length = p.len := by
    rw [List.getD_eq_getElem _ _ (hvl ▸ hi)]; exact hvw _ (List.getElem_mem _)
  have hlen := length_stW_le p k aux cs xs t _ hG ht.le hvl hvw
  have hrest := length_rest_le p aux cs xs t _ hG ht.le hvl hvw
  rw [stW] at hlen ⊢
  rw [run_block p k _ _ _ hlen]
  rw [show PMF.pure (stW p k aux cs (t + 1) (prog p f xs cs (t + 1))) =
      ((g.machine IterOneWay.Alg.eval).run
        (encodeTuple [owPw p k, (prog p f xs cs t).getD (t / p.iters) []])).bind
        (fun _ => PMF.pure (stW p k aux cs (t + 1) (prog p f xs cs (t + 1)))) from
      (PMF.bind_const _ _).symm]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hw' := out_g p k f g hf hfl hn _ hcur w hw
  rw [stepM, run_fixM_of_le _ _ ?_]
  · congr 1
    simp only [stepF, decL_encodeTuple, List.getD_cons_zero, List.getD_cons_succ,
      map_length_unary, length_unary]
    rw [hw', ← Tape.Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single,
      prog_succ p f xs cs hG.csLe t ht]
  · rw [PRFMAC.length_two, hw', Tape.Prog.length_frame, hfl _ hcur, stepBound]
    omega

/-- **The chains with the loop machine**: from `stW aux cs 0 xs`, `N d` rounds of "`g` on the
current value, then `stepM`", then `Fin`, is `Fin` on the state with the values
`sigVals f xs cs = ⟨f^{(cᵢ)}(xᵢ)⟩`. -/
theorem run_loop_st (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0 < p.len) (Fin : Machine) (aux : List Bool) (cs : List ℕ) (xs : List (List Bool))
    (hG : Good p aux cs xs) :
    (MLoop.loopMachine (g.machine IterOneWay.Alg.eval) (stepM p k) Fin (stBound p k)
        (p.chains * p.iters)).run (stW p k aux cs 0 xs) =
      Fin.run (stW p k aux cs (p.chains * p.iters) (sigVals f xs cs)) := by
  set G := g.machine IterOneWay.Alg.eval
  set T := p.chains * p.iters with hT
  have hlen : ∀ t, t ≤ T → (stW p k aux cs t (prog p f xs cs t)).length ≤ stBound p k :=
    fun t ht => length_stW_le p k aux cs xs t _ hG ht (length_prog p f xs cs t)
      (words_prog p f hfl xs cs hG.xsLen hG.words t)
  let Inv : ℕ → List Bool → Prop := fun j x =>
    ∃ t, t + j = T ∧ x = stW p k aux cs t (prog p f xs cs t)
  have hround : ∀ j x, Inv (j + 1) x → ∃ u rest, x = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => (stepM p k).run (MultiTapeTM.frame w ++ rest)) =
        (block p k G).run x := by
    rintro j x ⟨t, htj, rfl⟩
    have hl := hlen t (by omega)
    rw [stW] at hl ⊢
    refine ⟨_, _, Tape.Prog.encodeTuple_cons _ _, ?_⟩
    rw [run_block p k G _ _ hl]
    rfl
  have hinv : ∀ j x, Inv (j + 1) x → ∀ y ∈ ((block p k G).run x).support, Inv j y := by
    rintro j x ⟨t, htj, rfl⟩ y hy
    rw [run_block_st p k f g hf hfl hn aux cs xs hG t (by omega), PMF.support_pure,
      Set.mem_singleton_iff] at hy
    exact ⟨t + 1, by omega, hy⟩
  have hk : ∀ j t, t + j = T →
      kpow (block p k G).run j (stW p k aux cs t (prog p f xs cs t)) =
        PMF.pure (stW p k aux cs T (prog p f xs cs T)) := by
    intro j
    induction j with
    | zero => intro t ht; rw [kpow, show t = T by omega]
    | succ j ih =>
      intro t ht
      show ((block p k G).run _).bind _ = _
      rw [run_block_st p k f g hf hfl hn aux cs xs hG t (by omega), PMF.pure_bind]
      exact ih (t + 1) (by omega)
  have h0 : stW p k aux cs 0 xs = stW p k aux cs 0 (prog p f xs cs 0) := by
    rw [prog_zero p f xs cs hG.xsLen]
  rw [h0, MLoop.run_loopMachine (block p k G).run Inv hround hinv (stBound p k) T _
    ⟨0, by omega, rfl⟩ (hlen 0 (by omega)), hk T 0 (by omega), PMF.pure_bind,
    prog_full p f xs cs hG.csLen hG.csLe]

end Chain

end Foundations.Winternitz
