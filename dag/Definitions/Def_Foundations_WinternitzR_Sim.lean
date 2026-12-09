import Definitions.Def_Foundations_Winternitz_ReductionOne
import Definitions.Def_Foundations_Winternitz_Chain
import Definitions.Def_Foundations_Lamport_Reduction

/-!
# The simulation state of the Winternitz reduction: the full chain table

Boneh–Shoup (v0.6), Section 14.3, proof of **Theorem 14.4** (p. 592). The reduction `B` of
`Def_Foundations_Winternitz_ReductionOne` (`ReductionLaw1`, the query `1^1` and `y = f(x)`)
simulates the one-time signing challenger for the forger `A`. Its machine
(`Def_Foundations_WinternitzR_Reduction`) runs `A` inlined against a joint oracle whose handler
routines (`Def_Foundations_WinternitzR_Handler`) must not depend on `f`: so the simulation state
carries **every chain value `B` may need**, precomputed before `A` starts.

## The table

For the position `j` (chain `a = ⌊j/d⌋`, level `L`), the keys `xs` and the challenge `y`, the
bases are `xs.set a y` (`baseW`: chain `a` restarts from `y`), and the table (`tableOf`) is the
list of the `N (d + 1)` values `f^{(l)}(baseᵢ)`, `i < N`, `l ≤ d`, entry `i (d + 1) + l`
(`getD_tableOf`). It is `sigVals f (bases …) counts` for the chain parameters `tp p` with
`N (d + 1)` chains, so the chain loop of `Def_Foundations_Winternitz_Chain` computes it.

* `pkT j tbl`: the public key `simPk` read off the table (`pkT_eq`): entry `a` is
  `f^{(d − L)}(y)`, the other entries `f^{(d)}(xᵢ)`;
* `simAnsT j tbl m`: the simulated signature `simAns` read off the table (`simAnsT_eq`, for
  messages `m` and `P` into `I_d^N`): chain `a` is `f^{(sₐ − L)}(y)`, chain `i ≠ a` is
  `f^{(sᵢ)}(xᵢ)`, and the empty word when `Needs`.

## The joint oracle

The state is `LamportR.St` (`A`'s input, `j`, the table, whether the signing query was answered)
with the encoding `LamportR.encSt`. `jointOW` answers the inner fetch (channel `1`, the empty
query) with `A`'s input and the first signing query `m` (channel `0`) with `simAnsT j tbl m`.
`runWith_jointOW`: `A` against it runs as `A` against `oracleWith p (simAnsT j tbl)`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.WinternitzR

open SigabaNeo Cslib Foundations.Winternitz Foundations.Glue

variable (p : Params)

/-! ### The table -/

/-- The chain parameters of the table: `N (d + 1)` chains. -/
def tp : Params := { p with chains := p.chains * (p.iters + 1) }

/-- The bases of the table: entry `q` is `zs_{⌊q/(d+1)⌋}`. -/
def bases (zs : List (List Bool)) : List (List Bool) :=
  (List.range (p.chains * (p.iters + 1))).map fun q => zs.getD (q / (p.iters + 1)) []

/-- The counts of the table: entry `q` is `q mod (d + 1)`. -/
def counts : List ℕ :=
  (List.range (p.chains * (p.iters + 1))).map fun q => q % (p.iters + 1)

/-- The bases of `B`: chain `⌊j/d⌋` restarts from `y`. -/
def baseW (xs : List (List Bool)) (y : List Bool) (j : ℕ) : List (List Bool) :=
  xs.set (chainOf p j) y

/-- **The chain table**: entry `i (d + 1) + l` is `f^{(l)}(zsᵢ)`. -/
def tableOf (f : List Bool → List Bool) (zs : List (List Bool)) : List (List Bool) :=
  sigVals f (bases p zs) (counts p)

theorem length_counts : (counts p).length = p.chains * (p.iters + 1) := by simp [counts]

theorem length_bases (zs : List (List Bool)) :
    (bases p zs).length = p.chains * (p.iters + 1) := by simp [bases]

theorem length_tableOf (f : List Bool → List Bool) (zs : List (List Bool)) :
    (tableOf p f zs).length = p.chains * (p.iters + 1) := by
  rw [tableOf, length_sigVals, length_counts]

theorem idx_lt {i l : ℕ} (hi : i < p.chains) (hl : l ≤ p.iters) :
    i * (p.iters + 1) + l < p.chains * (p.iters + 1) := by
  have : (i + 1) * (p.iters + 1) ≤ p.chains * (p.iters + 1) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at this
  omega

theorem idx_div {i l : ℕ} (hl : l ≤ p.iters) : (i * (p.iters + 1) + l) / (p.iters + 1) = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem idx_mod {i l : ℕ} (hl : l ≤ p.iters) : (i * (p.iters + 1) + l) % (p.iters + 1) = l := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- **The entries of the table.** -/
theorem getD_tableOf (f : List Bool → List Bool) (zs : List (List Bool)) {i l : ℕ}
    (hi : i < p.chains) (hl : l ≤ p.iters) :
    (tableOf p f zs).getD (i * (p.iters + 1) + l) [] = f^[l] (zs.getD i []) := by
  have hq := idx_lt p hi hl
  rw [tableOf, getD_sigVals f _ (by rw [length_counts]; exact hq)]
  unfold counts bases
  rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getD_eq_getElem _ _ (by simpa using hq)]
  simp only [List.getElem_map, List.getElem_range]
  rw [idx_mod p hl, idx_div p hl]

theorem words_tableOf (f : List Bool → List Bool) (hfl : LenPres p.len f) (zs : List (List Bool))
    (hw : ∀ z ∈ zs, z.length = p.len) (hzs : zs.length = p.chains) :
    ∀ z ∈ tableOf p f zs, z.length = p.len := by
  intro z hz
  unfold tableOf sigVals at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  refine iterate_len hfl _ _ ?_
  rw [length_counts] at hq
  unfold bases
  rw [List.getD_eq_getElem _ _ (by simpa using hq)]
  simp only [List.getElem_map, List.getElem_range]
  have : q / (p.iters + 1) < zs.length := by
    rw [hzs]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  rw [List.getD_eq_getElem _ _ this]
  exact hw _ (List.getElem_mem _)

theorem words_baseW (xs : List (List Bool)) (y : List Bool) (j : ℕ)
    (hw : ∀ x ∈ xs, x.length = p.len) (hy : y.length = p.len) :
    ∀ z ∈ baseW p xs y j, z.length = p.len := by
  intro z hz
  rcases List.mem_or_eq_of_mem_set hz with hz | rfl
  · exact hw z hz
  · exact hy

theorem length_baseW (xs : List (List Bool)) (y : List Bool) (j : ℕ) :
    (baseW p xs y j).length = xs.length := by simp [baseW]

/-! ### The public key and the signatures from the table -/

/-- The public key read off the table. -/
def pkT (j : ℕ) (tbl : List (List Bool)) : List (List Bool) :=
  (List.range p.chains).map fun i =>
    if i = chainOf p j then tbl.getD (i * (p.iters + 1) + (p.iters - levelOf p j)) []
    else tbl.getD (i * (p.iters + 1) + p.iters) []

open Classical in
/-- The simulated signature read off the table. -/
noncomputable def simAnsT (P : List Bool → List ℕ) (j : ℕ) (tbl : List (List Bool))
    (m : List Bool) : List Bool :=
  if Needs p P j m then []
  else encodeTuple ((List.range p.chains).map fun i =>
    if i = chainOf p j then tbl.getD (i * (p.iters + 1) + ((P m).getD i 0 - levelOf p j)) []
    else tbl.getD (i * (p.iters + 1) + (P m).getD i 0) [])

theorem getD_baseW_self (xs : List (List Bool)) (y : List Bool) (j : ℕ)
    (h : chainOf p j < xs.length) : (baseW p xs y j).getD (chainOf p j) [] = y :=
  getD_set_self y h

theorem getD_baseW_ne (xs : List (List Bool)) (y : List Bool) (j : ℕ) {i : ℕ}
    (h : i ≠ chainOf p j) : (baseW p xs y j).getD i [] = xs.getD i [] :=
  getD_set_ne xs y (Ne.symm h)

/-- **The public key of the table** is `simPk`. -/
theorem pkT_eq (f : List Bool → List Bool) (xs : List (List Bool)) (hxs : xs.length = p.chains)
    (y : List Bool) (j : ℕ) :
    pkT p j (tableOf p f (baseW p xs y j)) = simPk p f j xs y := by
  refine List.ext_getElem (by simp [pkT, simPk, hxs]) fun i h1 h2 => ?_
  have hi : i < p.chains := by simpa [pkT] using h1
  simp only [pkT, List.getElem_map, List.getElem_range, simPk, List.getElem_set]
  by_cases ha : i = chainOf p j
  · subst ha
    rw [if_pos rfl, if_pos rfl, getD_tableOf p f _ hi (by omega),
      getD_baseW_self p xs y j (by omega)]
  · rw [if_neg ha, if_neg (Ne.symm ha), getD_tableOf p f _ hi le_rfl, getD_baseW_ne p xs y j ha]
    simp [List.getElem?_eq_getElem (show i < xs.length by omega)]

/-- **The simulated signature of the table** is `simAns` (on messages, `P` into `I_d^N`). -/
theorem simAnsT_eq (P : List Bool → List ℕ) (hR : IntoRange p.msgLen p.iters p.chains P)
    (f : List Bool → List Bool) (xs : List (List Bool)) (hxs : xs.length = p.chains)
    (y : List Bool) (j : ℕ) (m : List Bool) (hm : m.length = p.msgLen) :
    simAnsT p P j (tableOf p f (baseW p xs y j)) m = simAns p f P j xs y m := by
  obtain ⟨hPl, hPd⟩ := hR m hm
  unfold simAnsT simAns
  split_ifs with hN
  · rfl
  · congr 1
    unfold simVals
    rw [hPl]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < p.chains := List.mem_range.1 hi
    have hd := hPd i hi'
    by_cases ha : i = chainOf p j
    · rw [if_pos ha, if_pos ha]
      subst ha
      rw [getD_tableOf p f _ hi' (by omega), getD_baseW_self p xs y j (by omega)]
    · rw [if_neg ha, if_neg ha, getD_tableOf p f _ hi' hd, getD_baseW_ne p xs y j ha]

/-! ### The joint oracle -/

/-- **The joint oracle** of the inner fetch and of the simulated signing challenger with the
table: channel `1` answers the empty query with `A`'s input; channel `0` answers the first
message `m` with `simAnsT j tbl m`. -/
noncomputable def jointOW (P : List Bool → List ℕ) :
    Fin 2 × List Bool → StateT LamportR.St PMF (List Bool) := fun q s =>
  if q.1 = 1 then
    (if q.2 = [] then PMF.pure (s.1, s) else PMF.pure ([], s))
  else if Signature.IsMsg (sigParams p) q.2 ∧ s.2.2.2 = false then
    PMF.pure (simAnsT p P s.2.1 s.2.2.1 q.2, (s.1, s.2.1, s.2.2.1, true))
  else PMF.pure ([], s)

/-- The joint state of a log of the one-time signing challenger. -/
def rel (a : List Bool) (j : ℕ) (tbl : List (List Bool)) (log : Log) : LamportR.St :=
  (a, j, tbl, decide (log ≠ []))

theorem jointOW_rel (P : List Bool → List ℕ) (a : List Bool) (j : ℕ) (tbl : List (List Bool))
    (q : Fin 1 × List Bool) (log : Log) :
    jointOW p P (q.1.castSucc, q.2) (rel a j tbl log) =
      (oracleWith p (simAnsT p P j tbl) q log).map (fun x => (x.1, rel a j tbl x.2)) := by
  have h1 : (q.1.castSucc : Fin 2) ≠ 1 := by
    have : q.1 = 0 := Subsingleton.elim _ _
    rw [this]; decide
  unfold jointOW oracleWith
  simp only [h1, if_false]
  by_cases hm : Signature.IsMsg (sigParams p) q.2
  · by_cases hl : log = []
    · subst hl
      simp [hm, rel]
    · have hl' : ¬ log.length < 1 := by
        intro h; exact hl (List.length_eq_zero_iff.mp (by omega))
      simp [hm, rel, hl, hl']
  · simp [hm, rel]

/-- **`A` against the joint oracle** runs as against the simulated signing challenger. -/
theorem runWith_jointOW (P : List Bool → List ℕ) (A : Machine 1) (a : List Bool) (j : ℕ)
    (tbl : List (List Bool)) :
    A.runWith (fun q => jointOW p P (q.1.castSucc, q.2)) a (a, j, tbl, false) =
      (A.runWith (oracleWith p (simAnsT p P j tbl)) a []).map (fun x => (x.1, rel a j tbl x.2)) := by
  unfold Machine.runWith
  exact OneShot.runWith_relabel _ _ (rel a j tbl) (fun q log => jointOW_rel p P a j tbl q log) _ []

/-- The one-time signing challenger only reads its answers on messages. -/
theorem oracleWith_congr (ans ans' : List Bool → List Bool)
    (h : ∀ m : List Bool, m.length = p.msgLen → ans m = ans' m) :
    oracleWith p ans = oracleWith p ans' := by
  funext q log
  unfold oracleWith
  by_cases hm : Signature.IsMsg (sigParams p) q.2
  · rw [h q.2 (isMsg_sigParams.1 hm)]
  · simp [hm]

/-! ### The invariant and the bounds -/

/-- The length of `A`'s input on public keys of `N` words of `n` bits. -/
def advLenW : ℕ := (advInput p (List.replicate p.chains (List.replicate p.len false))).length

theorem length_advInput (ys : List (List Bool)) (hl : ys.length = p.chains)
    (hw : ∀ y ∈ ys, y.length = p.len) : (advInput p ys).length = advLenW p := by
  have h1 := length_encodeTuple_eq ys p.len hw
  have h2 := length_encodeTuple_eq (List.replicate p.chains (List.replicate p.len false))
    p.len (fun y hy => by rw [(List.mem_replicate.1 hy).2]; simp)
  rw [advLenW, advInput, advInput, PRFMAC.length_two, PRFMAC.length_two, h1, h2, hl]
  simp

/-- **The invariant** of the simulation states. -/
structure InvW (s : LamportR.St) : Prop where
  adv : s.1.length ≤ advLenW p
  pos : s.2.1 ≤ p.chains * p.iters
  keys : s.2.2.1.length = p.chains * (p.iters + 1)
  words : ∀ x ∈ s.2.2.1, x.length = p.len

/-- The bound on the answers of the joint oracle. -/
def ansBoundW : ℕ := advLenW p + p.chains * (2 * p.len + 1)

/-- The bound on the encoded states. -/
def stLenW : ℕ :=
  2 * advLenW p + 2 * (p.chains * p.iters) + 2 * (p.chains * (p.iters + 1) * (2 * p.len + 1)) + 6

theorem length_encSt_le (s : LamportR.St) (hs : InvW p s) :
    (LamportR.encSt s).length ≤ stLenW p := by
  rw [LamportR.length_encSt, length_encodeTuple_eq _ p.len hs.words, hs.keys, stLenW]
  have := hs.adv
  have := hs.pos
  omega

theorem length_getD_le (tbl : List (List Bool)) (hw : ∀ x ∈ tbl, x.length = p.len) (q : ℕ) :
    (tbl.getD q []).length ≤ p.len := by
  by_cases h : q < tbl.length
  · rw [List.getD_eq_getElem _ _ h]; exact (hw _ (List.getElem_mem h)).le
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem length_simAnsT_le (P : List Bool → List ℕ) (j : ℕ) (tbl : List (List Bool))
    (hw : ∀ x ∈ tbl, x.length = p.len) (m : List Bool) :
    (simAnsT p P j tbl m).length ≤ p.chains * (2 * p.len + 1) := by
  unfold simAnsT
  split_ifs
  · simp
  · have h := length_encodeTuple_le ((List.range p.chains).map fun i =>
      if i = chainOf p j then tbl.getD (i * (p.iters + 1) + ((P m).getD i 0 - levelOf p j)) []
      else tbl.getD (i * (p.iters + 1) + (P m).getD i 0) []) p.len (fun a ha => by
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨i, -, rfl⟩ := ha
        split_ifs <;> exact length_getD_le p tbl hw _)
    simpa using h

theorem inv_jointOW (P : List Bool → List ℕ) (o : Fin 2) (b : List Bool) (s : LamportR.St)
    (hs : InvW p s) (r : List Bool × LamportR.St) (hr : r ∈ (jointOW p P (o, b) s).support) :
    InvW p r.2 ∧ r.1.length ≤ ansBoundW p := by
  unfold jointOW at hr
  simp only at hr
  split_ifs at hr with h1 h2 h3 <;> rw [PMF.mem_support_pure_iff] at hr <;> subst hr
  · exact ⟨hs, by have := hs.adv; simp only [ansBoundW]; omega⟩
  · exact ⟨hs, by simp⟩
  · refine ⟨⟨hs.adv, hs.pos, hs.keys, hs.words⟩, ?_⟩
    have := length_simAnsT_le p P s.2.1 s.2.2.1 hs.words b
    simp only [ansBoundW]
    omega
  · exact ⟨hs, by simp⟩

end Foundations.WinternitzR
