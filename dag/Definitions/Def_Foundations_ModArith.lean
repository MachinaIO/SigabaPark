import SigabaNeoStd.Machines.Prog.Words
import SigabaNeoStd.Machines.Prog.Macros

/-!
# Modular arithmetic as tape programs

A reusable kit of tape programs (`SigabaNeo.Tape.Prog`) for arithmetic modulo an arbitrary
modulus `m` given **as a word** (not hard-wired), on little-endian words of a fixed width `W`
(the encoding of `SigabaNeoStd.Lattices.Algo.Words`: `val`, `toBits`; the element encoding
`DLog.bitsLE w` of `Def_Foundations_DLog_Group` is `toBits w`, see `Def_Foundations_DH_Machines`).
It builds on the fixed-width adder, comparator and subtractor of
`SigabaNeoStd.Machines.Prog.Words` (`addP`, `ltP`, `subP`). Every program is in the fragment
`Prog.NoGrow` (deterministic, never lengthening a word), written over a small fixed set of tapes
and placed on any distinct tapes of a larger machine with `Prog.map` (`run_map_*`); scratch tapes
are blank before and after.

**Width condition.** All three programs ask for `2m ≤ 2^W` (one spare bit: then the sum of two
residues does not overflow) and `W ≥ 1`.

| Program | Tapes | Result on tape `0` | Run lemma | Time on words `≤ L` | States |
| --- | --- | --- | --- | --- | --- |
| `addModP` | `Prog 13`: `1` `a`, `2` `b`, `3` `m` | `toBits W ((a + b) mod m)` (`addModW`) | `run_addModP` | `349 (L+1)²` | `3919` |
| `mulModP` | `Prog 20`: `1` `x`, `2` `y`, `3` `m` | `toBits W ((x · y) mod m)` (`mulModW`) | `run_mulModP` | `757 (L+1)³` | `8526` |
| `powModP` | `Prog 28`: `1` `b`, `2` `e`, `3` `m`, `4` `c` | `toBits W ((c · b^e) mod m)` (`powModW`) | `run_powModP` | `1570 (L+1)⁴` | `17704` |

Inputs: `a, b, x, b, c < m` of width `W`; `y` and `e` are words of **any** length (their bits
are consumed least significant first, one round per bit).

* `addModP`: `s := addW a b` (no overflow), `f := [s < m]` (`ltP`), and `s` or `subW s m`
  (`addMod_word`).
* `mulModP`: shift-and-add with reduction: `acc := 0`, `xs := x`; per bit of `y`: if set,
  `acc := acc + xs mod m`; `xs := xs + xs mod m` (`mmstep_iter`).
* `powModP`: square-and-multiply: `acc := c`, `bs := b`; per bit of `e`: if set,
  `acc := acc · bs mod m`; `bs := bs · bs mod m` (`pmstep_iter`).

**Reducing `t` random bits mod `q`** (the `expSampler` of `Def_Foundations_NumberKit`) is
`mulModP` with `x = 1`: `toBits W ((1 · val r) mod q)` for a word `r` of `t` coins.

The time bounds are `Prog.timeBound` bounds (`bounds_addModP`, `bounds_mulModP`,
`bounds_powModP`), read off the syntax (`Prog.bounds_of`), where `L` bounds the longest word of
the whole store; relabelling changes neither the time nor the states (`Prog.timeBound_map`,
`Prog.size_map`).
-/

namespace Foundations.ModArith

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo
open SigabaNeo.Tape.Prog

/-! ### Words and values -/

theorem toBits_lt_val {W v : ℕ} (hv : v < 2 ^ W) : val (toBits W v) = v := by
  rw [val_toBits, Nat.mod_eq_of_lt hv]

theorem take_toBits : ∀ (j K n : ℕ), j ≤ K → (toBits K n).take j = toBits j n
  | 0, K, n, _ => by simp [toBits]
  | j + 1, 0, n, h => by omega
  | j + 1, K + 1, n, h => by
    simp only [toBits, List.take_succ_cons]
    rw [take_toBits j K (n / 2) (by omega)]

theorem val_subW_of_le {x y : List Bool} (hl : x.length = y.length) (h : val y ≤ val x) :
    val (subW x y) = val x - val y := by
  have h1 := val_notW y
  have h2 := val_lt x
  rw [subW, val_addc, hl]
  have e : val x + val (notW y) + (true).toNat = (val x - val y) + 2 ^ y.length := by
    simp only [Bool.toNat_true]; omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [← hl]; omega)]

theorem val_addW_of_lt {x y : List Bool} (h : val x + val y < 2 ^ x.length) :
    val (addW x y) = val x + val y := by
  rw [addW, val_addc, Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt h]

/-- The word of `(a + b) mod m`, as wide as `m`. -/
def addModW (m a b : List Bool) : List Bool := toBits m.length ((val a + val b) % val m)

/-- **The reduced sum.** For words `a`, `b`, `m` of width `W` with `a, b < m` and `2m ≤ 2^W`, the
sum `addW a b` does not overflow, and one conditional subtraction reduces it. -/
theorem addMod_word {a b m : List Bool} (ha : a.length = m.length) (hb : b.length = m.length)
    (hav : val a < val m) (hbv : val b < val m) (hm : 2 * val m ≤ 2 ^ m.length) :
    (if val (addW a b) < val m then addW a b else subW (addW a b) m) = addModW m a b := by
  have hS : val (addW a b) = val a + val b := val_addW_of_lt (by rw [ha]; omega)
  have hlen : (addW a b).length = m.length := by simp [ha]
  unfold addModW
  split_ifs with h
  · rw [hS] at h
    rw [Nat.mod_eq_of_lt h, ← hS, ← hlen, toBits_val]
  · rw [hS] at h
    have hsub : val (subW (addW a b) m) = val a + val b - val m := by
      rw [val_subW_of_le hlen (by omega), hS]
    have hmod : (val a + val b) % val m = val a + val b - val m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, ← hsub, ← (show (subW (addW a b) m).length = m.length by simp [ha]), toBits_val]

/-! ### Modular addition -/

/-- The tapes of the adder inside `addModP`: `4 := addW (s 1) (s 2)`. -/
def uAdd : Fin 11 → Fin 13 := ![4, 5, 1, 2, 6, 7, 8, 9, 10, 11, 12]
/-- The tapes of the comparison and the subtraction inside `addModP`: `0 := op (s 4) (s 3)`. -/
def uCmp : Fin 11 → Fin 13 := ![0, 5, 4, 3, 6, 7, 8, 9, 10, 11, 12]

theorem uAdd_inj : Function.Injective uAdd := by decide
theorem uCmp_inj : Function.Injective uCmp := by decide

/-- **Modular addition** (`Prog 13`; `0` output, `1` `a`, `2` `b`, `3` `m`, `4 … 12` scratch):
`0 := (a + b) mod m`. -/
def addModP : Prog 13 :=
  map uAdd addP ⨾ map uCmp ltP ⨾ ifBit 0 (cp 0 4) (map uCmp subP) ⨾ clr 4

/-- The scratch tapes `4 … 12` of `addModP` are blank. -/
def Clean13 (s : Store 13) : Prop := ∀ i : Fin 13, 4 ≤ i.val → s i = []

theorem run_addModP (s : Store 13) (hs : Clean13 s) (ha : (s 1).length = (s 3).length)
    (hb : (s 2).length = (s 3).length) (hW : s 3 ≠ []) (hav : val (s 1) < val (s 3))
    (hbv : val (s 2) < val (s 3)) (hm : 2 * val (s 3) ≤ 2 ^ (s 3).length) :
    run addModP s = Function.update s 0 (addModW (s 3) (s 1) (s 2)) := by
  have c : ∀ i : Fin 13, 4 ≤ i.val → s i = [] := hs
  set S := addW (s 1) (s 2) with hS
  have hSl : S.length = (s 3).length := by simp [hS, ha]
  have hSne : S ≠ [] := by
    intro h; apply hW; rw [← List.length_eq_zero_iff, ← hSl, h]; rfl
  -- the sum
  have r1 : run (map uAdd addP) s = Function.update s 4 S :=
    run_map_eq_update uAdd_inj addP s 0 _ (run_addP _
      ⟨c 5 (by decide), fun i hi => by fin_cases i <;> simp_all [uAdd]⟩)
  -- the comparison
  set s1 := Function.update s 4 S with hs1
  have cl1 : Clean11 (s1 ∘ uCmp) :=
    ⟨by simp [hs1, uCmp, c 5 (by decide)], fun i hi => by
      fin_cases i <;> simp_all [uCmp, hs1]⟩
  have r2 : run (map uCmp ltP) s1 = Function.update s1 0 [decide (val S < val (s 3))] := by
    refine run_map_eq_update uCmp_inj ltP s1 0 _ ?_
    have := run_ltP _ cl1 (by simp [uCmp, hs1, hSl]) (by simp [uCmp, hs1, hSne])
    simpa [uCmp, hs1] using this
  set s2 := Function.update s1 0 [decide (val S < val (s 3))] with hs2
  have cl2 : Clean11 (s2 ∘ uCmp) :=
    ⟨by simp [hs2, hs1, uCmp, c 5 (by decide)], fun i hi => by
      fin_cases i <;> simp_all [uCmp, hs1, hs2]⟩
  have r3 : run (map uCmp subP) s2 = Function.update s2 0 (subW S (s 3)) := by
    refine run_map_eq_update uCmp_inj subP s2 0 _ ?_
    have := run_subP _ cl2 (by simp [uCmp, hs2, hs1, hSl])
    simpa [uCmp, hs2, hs1] using this
  have key := addMod_word ha hb hav hbv hm
  rw [← hS] at key
  simp only [addModP, run_seq, r1, run_ifBit]
  rw [r2]
  by_cases hlt : val S < val (s 3)
  · have : hd (s2 0) = true := by simp [hs2, hlt]
    rw [if_pos this, ← key, if_pos hlt]
    funext t
    simp only [run_copy, run_clear]
    fin_cases t <;> simp [hs2, hs1, c 4 (by decide)]
  · have : hd (s2 0) ≠ true := by simp [hs2, hlt]
    rw [if_neg this, r3, ← key, if_neg hlt]
    funext t
    simp only [run_clear]
    fin_cases t <;> simp [hs2, hs1, c 4 (by decide)]

theorem noGrow_addModP : addModP.NoGrow := rfl
theorem wf_addModP : addModP.WF := wf_of_wfB (by decide)


/-! ### Modular multiplication -/

/-- The word of `(x · y) mod m`, as wide as `m`. -/
def mulModW (m x y : List Bool) : List Bool := toBits m.length (val x * val y % val m)

/-- The tapes of the modular adder inside `mulModP` for the accumulator: `9 := (s 4 + s 5) mod m`. -/
def uAcc : Fin 13 → Fin 20 := ![9, 4, 5, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19]
/-- The tapes of the modular adder inside `mulModP` for the doubling: `9 := (s 5 + s 10) mod m`. -/
def uDbl : Fin 13 → Fin 20 := ![9, 5, 10, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem uAcc_inj : Function.Injective uAcc := by decide
theorem uDbl_inj : Function.Injective uDbl := by decide

/-- Tapes: `0` output, `1` `x`, `2` `y`, `3` `m`; scratch `4` accumulator, `5` the doubled `x`,
`6` the bits of `y`, `7` a bit, `8` the counter, `9` a result, `10` a copy, `11 … 19` the modular
adder's scratch. -/
def mulModInit : Prog 20 := cp 4 1 ⨾ setZero 4 ⨾ cp 5 1 ⨾ cp 6 2 ⨾ cp 8 2

/-- If the popped bit (tape `7`) is set, add the doubled `x` to the accumulator mod `m`. -/
def mmAdd : Prog 20 := ifBit 7 (map uAcc addModP ⨾ cp 4 9 ⨾ clr 9) (nop 4)

/-- Double `x` mod `m`. -/
def mmDbl : Prog 20 := cp 10 5 ⨾ map uDbl addModP ⨾ cp 5 9 ⨾ clr 9 ⨾ clr 10

/-- One round: if the next bit of `y` is set, add the doubled `x` to the accumulator mod `m`; double
it mod `m`. -/
def mulModBody : Prog 20 := pp 6 7 ⨾ mmAdd ⨾ mmDbl ⨾ clr 7

def mulModFin : Prog 20 := cp 0 4 ⨾ clr 4 ⨾ clr 5 ⨾ clr 6

/-- **Modular multiplication** (`Prog 20`; `0` output, `1` `x`, `2` `y`, `3` `m`, `4 … 19`
scratch): `0 := (x · y) mod m`, by `|y|` rounds of a conditional modular addition and a modular
doubling (least significant bit of `y` first). -/
def mulModP : Prog 20 := mulModInit ⨾ loop 8 mulModBody ⨾ mulModFin

/-- The scratch tapes `4 … 19` of `mulModP` are blank. -/
def Clean20 (s : Store 20) : Prop := ∀ i : Fin 20, 4 ≤ i.val → s i = []

/-- The abstract round of `mulModP`: (accumulator, doubled `x`, remaining bits of `y`). -/
def mmstep (m : List Bool) : List Bool × List Bool × List Bool → List Bool × List Bool × List Bool
  | (acc, xs, ys) => (cond (hd ys) (addModW m acc xs) acc, addModW m xs xs, ys.tail)

def mmG (s : Store 20) : List Bool × List Bool × List Bool → Store 20
  | (acc, xs, ys) => Function.update (Function.update (Function.update s 4 acc) 5 xs) 6 ys

/-- The invariant of the rounds: both registers as wide as `m` and reduced. -/
def mmI (m : List Bool) : List Bool × List Bool × List Bool → Prop
  | (acc, xs, _) => acc.length = m.length ∧ xs.length = m.length ∧ val acc < val m ∧ val xs < val m

theorem length_addModW (m a b : List Bool) : (addModW m a b).length = m.length := by
  simp [addModW]

theorem val_addModW {m : List Bool} (a b : List Bool) (hm : val m ≠ 0) :
    val (addModW m a b) = (val a + val b) % val m := by
  rw [addModW, toBits_lt_val]
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)) (val_lt m).le

theorem mmI_step {m : List Bool} (hm : val m ≠ 0) (a) (h : mmI m a) : mmI m (mmstep m a) := by
  obtain ⟨acc, xs, ys⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp := Nat.pos_of_ne_zero hm
  refine ⟨?_, length_addModW _ _ _, ?_, ?_⟩
  · cases hd ys <;> simp [length_addModW, h1]
  · cases hd ys
    · exact h3
    · simp only [cond_true]; rw [val_addModW _ _ hm]; exact Nat.mod_lt _ hp
  · rw [val_addModW _ _ hm]; exact Nat.mod_lt _ hp

theorem mmstep_iter {m : List Bool} (hm : val m ≠ 0) : ∀ (ys acc xs : List Bool),
    mmI m (acc, xs, ys) →
      mmI m ((mmstep m)^[ys.length] (acc, xs, ys)) ∧
      val ((mmstep m)^[ys.length] (acc, xs, ys)).1 = (val acc + val xs * val ys) % val m
  | [], acc, xs, h => by
    refine ⟨h, ?_⟩
    simp only [List.length_nil, Function.iterate_zero, id, val_nil, mul_zero, add_zero]
    exact (Nat.mod_eq_of_lt h.2.2.1).symm
  | y :: ys, acc, xs, h => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have h' := mmI_step hm _ h
    obtain ⟨hI, hv⟩ := mmstep_iter hm ys _ _ h'
    refine ⟨hI, ?_⟩
    simp only [mmstep, hd_cons, List.tail_cons] at hv ⊢
    rw [hv, val_cons, val_addModW _ _ hm]
    rw [← ZMod.natCast_eq_natCast_iff']
    cases y
    · simp only [cond_false, Bool.toNat_false]
      push_cast
      rw [ZMod.natCast_mod]
      push_cast
      ring
    · simp only [cond_true, Bool.toNat_true, val_addModW _ _ hm]
      push_cast
      rw [ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast
      ring

/-- `addModP` placed on the tapes `u`. -/
theorem run_map_addModP {k : ℕ} {u : Fin 13 → Fin k} (hu : Function.Injective u) (t : Store k)
    (hsc : ∀ i : Fin 13, 4 ≤ i.val → t (u i) = []) (ha : (t (u 1)).length = (t (u 3)).length)
    (hb : (t (u 2)).length = (t (u 3)).length) (hW : t (u 3) ≠ []) (hav : val (t (u 1)) < val (t (u 3)))
    (hbv : val (t (u 2)) < val (t (u 3))) (hm : 2 * val (t (u 3)) ≤ 2 ^ (t (u 3)).length) :
    run (map u addModP) t = Function.update t (u 0) (addModW (t (u 3)) (t (u 1)) (t (u 2))) :=
  run_map_eq_update hu _ t 0 _ (run_addModP (t ∘ u) hsc ha hb hW hav hbv hm)

theorem uAcc_scratch : ∀ i : Fin 13, 4 ≤ i.val → 11 ≤ (uAcc i).val := by decide
theorem uDbl_scratch : ∀ i : Fin 13, 4 ≤ i.val → 11 ≤ (uDbl i).val := by decide

/-- The conditional addition of a round. -/
theorem run_mmAdd (t : Store 20) (hc : ∀ i : Fin 20, 9 ≤ i.val → t i = []) (hm3 : t 3 ≠ [])
    (hmv : 2 * val (t 3) ≤ 2 ^ (t 3).length) (h1 : (t 4).length = (t 3).length)
    (h2 : (t 5).length = (t 3).length) (h3 : val (t 4) < val (t 3)) (h4 : val (t 5) < val (t 3)) :
    run mmAdd t =
      Function.update t 4 (cond (hd (t 7)) (addModW (t 3) (t 4) (t 5)) (t 4)) := by
  rw [mmAdd, run_ifBit]
  cases hy : hd (t 7)
  · simp
  · simp only [↓reduceIte, run_seq, cond_true]
    rw [run_map_addModP uAcc_inj t (fun i hi => hc _ (by have := uAcc_scratch i hi; omega))
      h1 h2 hm3 h3 h4 hmv]
    funext i
    simp only [run_copy, run_clear]
    fin_cases i <;> simp [uAcc, hc 9 (by decide)]

/-- The doubling of a round. -/
theorem run_mmDbl (t : Store 20) (hc : ∀ i : Fin 20, 9 ≤ i.val → t i = []) (hm3 : t 3 ≠ [])
    (hmv : 2 * val (t 3) ≤ 2 ^ (t 3).length) (h2 : (t 5).length = (t 3).length)
    (h4 : val (t 5) < val (t 3)) :
    run mmDbl t =
      Function.update t 5 (addModW (t 3) (t 5) (t 5)) := by
  simp only [mmDbl, run_seq, run_copy]
  set t1 := Function.update t 10 (t 5) with ht1
  have e1 : t1 (uDbl 1) = t 5 := by simp [ht1, uDbl]
  have e2 : t1 (uDbl 2) = t 5 := by simp [ht1, uDbl]
  have e3 : t1 (uDbl 3) = t 3 := by simp [ht1, uDbl]
  have hsc : ∀ i : Fin 13, 4 ≤ i.val → t1 (uDbl i) = [] := fun i hi => by
    have := uDbl_scratch i hi
    rw [ht1, Function.update_of_ne (by intro h; rw [h] at this; simp at this)]
    exact hc _ (by omega)
  rw [run_map_addModP uDbl_inj t1 hsc (by rw [e1, e3, h2]) (by rw [e2, e3, h2]) (by rw [e3]; exact hm3)
    (by rw [e1, e3]; exact h4) (by rw [e2, e3]; exact h4) (by rw [e3]; exact hmv), e1, e2, e3]
  funext i
  simp only [run_copy, run_clear]
  fin_cases i <;> simp [ht1, uDbl, hc 9 (by decide), hc 10 (by decide)]

theorem run_mulModBody (s : Store 20) (hs : Clean20 s) (hm3 : s 3 ≠ [])
    (hmv : 2 * val (s 3) ≤ 2 ^ (s 3).length) (a) (ha : mmI (s 3) a) (w : List Bool) :
    run mulModBody (Function.update (mmG s a) 8 w) =
      Function.update (mmG s (mmstep (s 3) a)) 8 w := by
  obtain ⟨acc, xs, ys⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have c : ∀ i : Fin 20, 4 ≤ i.val → s i = [] := hs
  set t0 := Function.update (Function.update (Function.update (mmG s (acc, xs, ys)) 8 w) 6
    ys.tail) 7 (ys.take 1) with ht0
  have e3 : t0 3 = s 3 := by simp [ht0, mmG]
  have e4 : t0 4 = acc := by simp [ht0, mmG]
  have e5 : t0 5 = xs := by simp [ht0, mmG]
  have e7 : hd (t0 7) = hd ys := by simp [ht0]
  have ec : ∀ i : Fin 20, 9 ≤ i.val → t0 i = [] := by
    intro i hi
    have h8 : i ≠ 8 := by intro h; subst h; simp at hi
    have h7 : i ≠ 7 := by intro h; subst h; simp at hi
    have h6 : i ≠ 6 := by intro h; subst h; simp at hi
    have h5 : i ≠ 5 := by intro h; subst h; simp at hi
    have h4 : i ≠ 4 := by intro h; subst h; simp at hi
    simp only [ht0, mmG, Function.update_of_ne h8, Function.update_of_ne h7,
      Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h4]
    exact c i (by omega)
  have e6 : Function.update (mmG s (acc, xs, ys)) 8 w 6 = ys := by simp [mmG]
  simp only [mulModBody, run_seq, run_pop]
  rw [e6, ← ht0, run_mmAdd t0 ec (by rw [e3]; exact hm3) (by rw [e3]; exact hmv) (by rw [e4, e3, h1])
    (by rw [e5, e3, h2]) (by rw [e4, e3]; exact h3) (by rw [e5, e3]; exact h4)]
  set t1 := Function.update t0 4 (cond (hd (t0 7)) (addModW (t0 3) (t0 4) (t0 5)) (t0 4)) with ht1
  have ec1 : ∀ i : Fin 20, 9 ≤ i.val → t1 i = [] := fun i hi => by
    rw [ht1, Function.update_of_ne (by intro h; subst h; simp at hi)]; exact ec i hi
  rw [run_mmDbl t1 ec1 (by simp [ht1, e3, hm3]) (by simp [ht1, e3, hmv]) (by simp [ht1, e3, e5, h2])
    (by simp [ht1, e3, e5, h4])]
  funext i
  simp only [run_clear, mmG, mmstep]
  fin_cases i <;> simp [ht1, ht0, mmG, c 7 (by decide)]

/-- **Modular multiplication**: `0 := toBits W ((x · y) mod m)` for `x, m` of width `W ≥ 1`,
`x < m`, `2m ≤ 2^W`, and any word `y`; the other tapes are unchanged. -/
theorem run_mulModP (s : Store 20) (hs : Clean20 s) (hx : (s 1).length = (s 3).length)
    (hm3 : s 3 ≠ []) (hxv : val (s 1) < val (s 3)) (hmv : 2 * val (s 3) ≤ 2 ^ (s 3).length) :
    run mulModP s = Function.update s 0 (mulModW (s 3) (s 1) (s 2)) := by
  have c : ∀ i : Fin 20, 4 ≤ i.val → s i = [] := hs
  have hmp : val (s 3) ≠ 0 := by omega
  have hinit : run mulModInit s =
      Function.update (mmG s (zeroW (s 3).length, s 1, s 2)) 8 (s 2) := by
    funext t
    simp only [mulModInit, mmG, run_seq, run_copy, run_setZero]
    fin_cases t <;> simp [zeroW, hx]
  have hI0 : mmI (s 3) (zeroW (s 3).length, s 1, s 2) :=
    ⟨by simp, hx, by rw [val_zeroW]; omega, hxv⟩
  have hloop := run_loop_iter 8 mulModBody (mmG s) (mmstep (s 3)) (mmI (s 3))
    (fun a w h => run_mulModBody s hs hm3 hmv a h w) (fun a h => mmI_step hmp a h) (s 2)
    (zeroW (s 3).length, s 1, s 2) hI0
  obtain ⟨hI, hv⟩ := mmstep_iter hmp (s 2) (zeroW (s 3).length) (s 1) hI0
  rw [mulModP, run_seq, run_seq, hinit, hloop]
  generalize hF : (mmstep (s 3))^[(s 2).length] (zeroW (s 3).length, s 1, s 2) = F at hI hv
  obtain ⟨acc, xs, ys⟩ := F
  have hres : acc = mulModW (s 3) (s 1) (s 2) := by
    have e : acc = toBits acc.length (val acc) := (toBits_val acc).symm
    simp only at hv
    rw [e, hI.1, hv, val_zeroW, zero_add]; rfl
  subst hres
  funext t
  simp only [mulModFin, mmG, run_seq, run_copy, run_clear]
  fin_cases t <;> simp [c 4 (by decide), c 5 (by decide), c 6 (by decide), c 8 (by decide)]

theorem noGrow_mulModP : mulModP.NoGrow := rfl
theorem wf_mulModP : mulModP.WF := wf_of_wfB (by decide)

/-- `mulModP` placed on the tapes `u`. -/
theorem run_map_mulModP {k : ℕ} {u : Fin 20 → Fin k} (hu : Function.Injective u) (t : Store k)
    (hsc : ∀ i : Fin 20, 4 ≤ i.val → t (u i) = []) (hx : (t (u 1)).length = (t (u 3)).length)
    (hW : t (u 3) ≠ []) (hxv : val (t (u 1)) < val (t (u 3)))
    (hm : 2 * val (t (u 3)) ≤ 2 ^ (t (u 3)).length) :
    run (map u mulModP) t = Function.update t (u 0) (mulModW (t (u 3)) (t (u 1)) (t (u 2))) :=
  run_map_eq_update hu _ t 0 _ (run_mulModP (t ∘ u) hsc hx hW hxv hm)

/-! ### Modular exponentiation -/

/-- The word of `(c · b^e) mod m`, as wide as `m`. -/
def powModW (m c b e : List Bool) : List Bool := toBits m.length (val c * val b ^ val e % val m)

/-- The tapes of the modular multiplier inside `powModP` for the accumulator:
`10 := (s 5 · s 6) mod m`. -/
def uMul : Fin 20 → Fin 28 :=
  ![10, 5, 6, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- The tapes of the modular multiplier inside `powModP` for the squaring:
`10 := (s 6 · s 11) mod m`. -/
def uSq : Fin 20 → Fin 28 :=
  ![10, 6, 11, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem uMul_inj : Function.Injective uMul := by decide
theorem uSq_inj : Function.Injective uSq := by decide
theorem uMul_scratch : ∀ i : Fin 20, 4 ≤ i.val → 12 ≤ (uMul i).val := by decide
theorem uSq_scratch : ∀ i : Fin 20, 4 ≤ i.val → 12 ≤ (uSq i).val := by decide

/-- Tapes: `0` output, `1` `b`, `2` `e`, `3` `m`, `4` `c`; scratch `5` accumulator, `6` the
squared base, `7` the bits of `e`, `8` a bit, `9` the counter, `10` a result, `11` a copy,
`12 … 27` the modular multiplier's scratch. -/
def powModInit : Prog 28 := cp 5 4 ⨾ cp 6 1 ⨾ cp 7 2 ⨾ cp 9 2

/-- If the popped bit (tape `8`) is set, multiply the accumulator by the squared base mod `m`. -/
def pmMul : Prog 28 := ifBit 8 (map uMul mulModP ⨾ cp 5 10 ⨾ clr 10) (nop 5)

/-- Square the base mod `m`. -/
def pmSq : Prog 28 := cp 11 6 ⨾ map uSq mulModP ⨾ cp 6 10 ⨾ clr 10 ⨾ clr 11

/-- One round of square-and-multiply. -/
def powModBody : Prog 28 := pp 7 8 ⨾ pmMul ⨾ pmSq ⨾ clr 8

def powModFin : Prog 28 := cp 0 5 ⨾ clr 5 ⨾ clr 6 ⨾ clr 7

/-- **Modular exponentiation** (`Prog 28`; `0` output, `1` `b`, `2` `e`, `3` `m`, `4` `c`,
`5 … 27` scratch): `0 := (c · b^e) mod m`, by `|e|` rounds of square-and-multiply (least
significant bit of `e` first). -/
def powModP : Prog 28 := powModInit ⨾ loop 9 powModBody ⨾ powModFin

/-- The scratch tapes `5 … 27` of `powModP` are blank. -/
def Clean28 (s : Store 28) : Prop := ∀ i : Fin 28, 5 ≤ i.val → s i = []

/-- The abstract round of `powModP`: (accumulator, squared base, remaining bits of `e`). -/
def pmstep (m : List Bool) : List Bool × List Bool × List Bool → List Bool × List Bool × List Bool
  | (acc, bs, es) => (cond (hd es) (mulModW m acc bs) acc, mulModW m bs bs, es.tail)

def pmG (s : Store 28) : List Bool × List Bool × List Bool → Store 28
  | (acc, bs, es) => Function.update (Function.update (Function.update s 5 acc) 6 bs) 7 es

theorem length_mulModW (m x y : List Bool) : (mulModW m x y).length = m.length := by
  simp [mulModW]

theorem val_mulModW {m : List Bool} (x y : List Bool) (hm : val m ≠ 0) :
    val (mulModW m x y) = val x * val y % val m := by
  rw [mulModW, toBits_lt_val]
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)) (val_lt m).le

theorem pmI_step {m : List Bool} (hm : val m ≠ 0) (a) (h : mmI m a) : mmI m (pmstep m a) := by
  obtain ⟨acc, bs, es⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp := Nat.pos_of_ne_zero hm
  refine ⟨?_, length_mulModW _ _ _, ?_, ?_⟩
  · cases hd es <;> simp [length_mulModW, h1]
  · cases hd es
    · exact h3
    · simp only [cond_true]; rw [val_mulModW _ _ hm]; exact Nat.mod_lt _ hp
  · rw [val_mulModW _ _ hm]; exact Nat.mod_lt _ hp

theorem pmstep_iter {m : List Bool} (hm : val m ≠ 0) : ∀ (es acc bs : List Bool),
    mmI m (acc, bs, es) →
      mmI m ((pmstep m)^[es.length] (acc, bs, es)) ∧
      val ((pmstep m)^[es.length] (acc, bs, es)).1 = val acc * val bs ^ val es % val m
  | [], acc, bs, h => by
    refine ⟨h, ?_⟩
    simp only [List.length_nil, Function.iterate_zero, id, val_nil, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt h.2.2.1).symm
  | y :: es, acc, bs, h => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have h' := pmI_step hm _ h
    obtain ⟨hI, hv⟩ := pmstep_iter hm es _ _ h'
    refine ⟨hI, ?_⟩
    simp only [pmstep, hd_cons, List.tail_cons] at hv ⊢
    rw [hv, val_cons, val_mulModW _ _ hm]
    rw [← ZMod.natCast_eq_natCast_iff']
    cases y
    · simp only [cond_false, Bool.toNat_false]
      push_cast
      rw [ZMod.natCast_mod]
      push_cast
      ring
    · simp only [cond_true, Bool.toNat_true, val_mulModW _ _ hm]
      push_cast
      rw [ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast
      ring

/-- The conditional multiplication of a round. -/
theorem run_pmMul (t : Store 28) (hc : ∀ i : Fin 28, 10 ≤ i.val → t i = []) (hm3 : t 3 ≠ [])
    (hmv : 2 * val (t 3) ≤ 2 ^ (t 3).length) (h1 : (t 5).length = (t 3).length)
    (h3 : val (t 5) < val (t 3)) :
    run pmMul t = Function.update t 5 (cond (hd (t 8)) (mulModW (t 3) (t 5) (t 6)) (t 5)) := by
  rw [pmMul, run_ifBit]
  cases hy : hd (t 8)
  · simp
  · simp only [↓reduceIte, run_seq, cond_true]
    rw [run_map_mulModP uMul_inj t (fun i hi => hc _ (by have := uMul_scratch i hi; omega))
      h1 hm3 h3 hmv]
    funext i
    simp only [run_copy, run_clear]
    fin_cases i <;> simp [uMul, hc 10 (by decide)]

/-- The squaring of a round. -/
theorem run_pmSq (t : Store 28) (hc : ∀ i : Fin 28, 10 ≤ i.val → t i = []) (hm3 : t 3 ≠ [])
    (hmv : 2 * val (t 3) ≤ 2 ^ (t 3).length) (h2 : (t 6).length = (t 3).length)
    (h4 : val (t 6) < val (t 3)) :
    run pmSq t = Function.update t 6 (mulModW (t 3) (t 6) (t 6)) := by
  simp only [pmSq, run_seq, run_copy]
  set t1 := Function.update t 11 (t 6) with ht1
  have e1 : t1 (uSq 1) = t 6 := by simp [ht1, uSq]
  have e2 : t1 (uSq 2) = t 6 := by simp [ht1, uSq]
  have e3 : t1 (uSq 3) = t 3 := by simp [ht1, uSq]
  have hsc : ∀ i : Fin 20, 4 ≤ i.val → t1 (uSq i) = [] := fun i hi => by
    have := uSq_scratch i hi
    rw [ht1, Function.update_of_ne (by intro h; rw [h] at this; simp at this)]
    exact hc _ (by omega)
  rw [run_map_mulModP uSq_inj t1 hsc (by rw [e1, e3, h2]) (by rw [e3]; exact hm3)
    (by rw [e1, e3]; exact h4) (by rw [e3]; exact hmv), e1, e2, e3]
  funext i
  simp only [run_copy, run_clear]
  fin_cases i <;> simp [ht1, uSq, hc 10 (by decide), hc 11 (by decide)]

theorem run_powModBody (s : Store 28) (hs : Clean28 s) (hm3 : s 3 ≠ [])
    (hmv : 2 * val (s 3) ≤ 2 ^ (s 3).length) (a) (ha : mmI (s 3) a) (w : List Bool) :
    run powModBody (Function.update (pmG s a) 9 w) =
      Function.update (pmG s (pmstep (s 3) a)) 9 w := by
  obtain ⟨acc, bs, es⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have c : ∀ i : Fin 28, 5 ≤ i.val → s i = [] := hs
  set t0 := Function.update (Function.update (Function.update (pmG s (acc, bs, es)) 9 w) 7
    es.tail) 8 (es.take 1) with ht0
  have e3 : t0 3 = s 3 := by simp [ht0, pmG]
  have e5 : t0 5 = acc := by simp [ht0, pmG]
  have e6 : t0 6 = bs := by simp [ht0, pmG]
  have ec : ∀ i : Fin 28, 10 ≤ i.val → t0 i = [] := by
    intro i hi
    have h9 : i ≠ 9 := by intro h; subst h; simp at hi
    have h8 : i ≠ 8 := by intro h; subst h; simp at hi
    have h7 : i ≠ 7 := by intro h; subst h; simp at hi
    have h6 : i ≠ 6 := by intro h; subst h; simp at hi
    have h5 : i ≠ 5 := by intro h; subst h; simp at hi
    simp only [ht0, pmG, Function.update_of_ne h9, Function.update_of_ne h8,
      Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h5]
    exact c i (by omega)
  have e7 : Function.update (pmG s (acc, bs, es)) 9 w 7 = es := by simp [pmG]
  simp only [powModBody, run_seq, run_pop]
  rw [e7, ← ht0, run_pmMul t0 ec (by rw [e3]; exact hm3) (by rw [e3]; exact hmv)
    (by rw [e5, e3, h1]) (by rw [e5, e3]; exact h3)]
  set t1 := Function.update t0 5 (cond (hd (t0 8)) (mulModW (t0 3) (t0 5) (t0 6)) (t0 5)) with ht1
  have ec1 : ∀ i : Fin 28, 10 ≤ i.val → t1 i = [] := fun i hi => by
    rw [ht1, Function.update_of_ne (by intro h; subst h; simp at hi)]; exact ec i hi
  rw [run_pmSq t1 ec1 (by simp [ht1, e3, hm3]) (by simp [ht1, e3, hmv]) (by simp [ht1, e3, e6, h2])
    (by simp [ht1, e3, e6, h4])]
  funext i
  simp only [run_clear, pmG, pmstep]
  fin_cases i <;> simp [ht1, ht0, pmG, c 8 (by decide)]

/-- **Modular exponentiation**: `0 := toBits W ((c · b^e) mod m)` for `b, c, m` of width
`W ≥ 1`, `b, c < m`, `2m ≤ 2^W`, and any word `e`; the other tapes are unchanged. -/
theorem run_powModP (s : Store 28) (hs : Clean28 s) (hb : (s 1).length = (s 3).length)
    (hc : (s 4).length = (s 3).length) (hm3 : s 3 ≠ []) (hbv : val (s 1) < val (s 3))
    (hcv : val (s 4) < val (s 3)) (hmv : 2 * val (s 3) ≤ 2 ^ (s 3).length) :
    run powModP s = Function.update s 0 (powModW (s 3) (s 4) (s 1) (s 2)) := by
  have c : ∀ i : Fin 28, 5 ≤ i.val → s i = [] := hs
  have hmp : val (s 3) ≠ 0 := by omega
  have hinit : run powModInit s = Function.update (pmG s (s 4, s 1, s 2)) 9 (s 2) := by
    funext t
    simp only [powModInit, pmG, run_seq, run_copy]
    fin_cases t <;> simp
  have hI0 : mmI (s 3) (s 4, s 1, s 2) := ⟨hc, hb, hcv, hbv⟩
  have hloop := run_loop_iter 9 powModBody (pmG s) (pmstep (s 3)) (mmI (s 3))
    (fun a w h => run_powModBody s hs hm3 hmv a h w) (fun a h => pmI_step hmp a h) (s 2)
    (s 4, s 1, s 2) hI0
  obtain ⟨hI, hv⟩ := pmstep_iter hmp (s 2) (s 4) (s 1) hI0
  rw [powModP, run_seq, run_seq, hinit, hloop]
  generalize hF : (pmstep (s 3))^[(s 2).length] (s 4, s 1, s 2) = F at hI hv
  obtain ⟨acc, bs, es⟩ := F
  have hres : acc = powModW (s 3) (s 4) (s 1) (s 2) := by
    have e : acc = toBits acc.length (val acc) := (toBits_val acc).symm
    simp only at hv
    rw [e, hI.1, hv]; rfl
  subst hres
  funext t
  simp only [powModFin, pmG, run_seq, run_copy, run_clear]
  fin_cases t <;> simp [c 5 (by decide), c 6 (by decide), c 7 (by decide), c 9 (by decide)]

theorem noGrow_powModP : powModP.NoGrow := rfl
theorem wf_powModP : powModP.WF := wf_of_wfB (by decide)

/-- `powModP` placed on the tapes `u`. -/
theorem run_map_powModP {k : ℕ} {u : Fin 28 → Fin k} (hu : Function.Injective u) (t : Store k)
    (hsc : ∀ i : Fin 28, 5 ≤ i.val → t (u i) = []) (hb : (t (u 1)).length = (t (u 3)).length)
    (hc : (t (u 4)).length = (t (u 3)).length) (hW : t (u 3) ≠ [])
    (hbv : val (t (u 1)) < val (t (u 3))) (hcv : val (t (u 4)) < val (t (u 3)))
    (hm : 2 * val (t (u 3)) ≤ 2 ^ (t (u 3)).length) :
    run (map u powModP) t =
      Function.update t (u 0) (powModW (t (u 3)) (t (u 4)) (t (u 1)) (t (u 2))) :=
  run_map_eq_update hu _ t 0 _ (run_powModP (t ∘ u) hsc hb hc hW hbv hcv hm)

/-! ### Bounds -/

/-- `addModP`: the time on words at most `L` long is at most `349 (L + 1)²`; `3919` states. -/
theorem bounds_addModP (L : ℕ) : lenBound addModP L = L ∧
    timeBound addModP L ≤ 349 * (L + 1) ^ 2 ∧ size addModP = 3919 :=
  bounds_of _ noGrow_addModP rfl rfl rfl L

/-- `mulModP`: the time on words at most `L` long is at most `757 (L + 1)³`; `8526` states. -/
theorem bounds_mulModP (L : ℕ) : lenBound mulModP L = L ∧
    timeBound mulModP L ≤ 757 * (L + 1) ^ 3 ∧ size mulModP = 8526 :=
  bounds_of _ noGrow_mulModP rfl rfl rfl L

/-- `powModP`: the time on words at most `L` long is at most `1570 (L + 1)⁴`; `17704` states. -/
theorem bounds_powModP (L : ℕ) : lenBound powModP L = L ∧
    timeBound powModP L ≤ 1570 * (L + 1) ^ 4 ∧ size powModP = 17704 :=
  bounds_of _ noGrow_powModP rfl rfl rfl L

theorem tbC_powModP : tbC powModP = 1570 := rfl
theorem tbD_powModP : tbD powModP = 4 := rfl
theorem tbC_mulModP : tbC mulModP = 757 := rfl
theorem tbD_mulModP : tbD mulModP = 3 := rfl

end Foundations.ModArith
