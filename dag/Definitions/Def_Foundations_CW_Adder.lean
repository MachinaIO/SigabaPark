import Definitions.Def_Foundations_EtM_RedCore
import Definitions.Def_Foundations_Impl_CarterWegman
import SigabaNeoStd.Machines.Prog.Arith

/-!
# The tag adder of the Carter–Wegman MAC as a tape program

Boneh–Shoup (v0.6), Section 7.4 (p. 266): the Carter–Wegman tag value is `v = H(k₁, m) + F(k₂, r)`
in `Z_N`, `N = 2^m`; `Def_Foundations_Impl_CarterWegman` writes it `addTag m h y =
toBits m (wordVal h + wordVal y)` for words `h`, `y` of **any** lengths (least significant bit
first). This file gives a loop-free, coin-free program `addP m : Prog 42` that appends
`addTag m h y` to tape `26`, with `h` on tape `24`, `y` on tape `25` and the scratch tapes
`30 … 33` blank before and after (`run_addP`):

* `A := take m (h ++ 0^m)` and `B := take m (y ++ 0^m)` (the residues of `h`, `y` mod `2^m` as
  `m`-bit words), reversed into big-endian words (`revN`);
* the core's carry primitive adds them modulo `2^m` (`bitsVal_add`);
* the sum reversed back is `toBits m (val h + val y)` (`addTag_eq_carry`).

Also: `revN` (reverse the first `n` bits of a tape onto another), `eqTagP` (decide the equality of
two tapes), and the structural facts (`LoopFree`, `CoinFree`, `pcount`, preserved tapes).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.CWA

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Foundations.ElGamalM Foundations.ElGamalM.ElG

/-! ### Values -/

theorem bitsVal_append_single : ∀ (l : List Bool) (b : Bool),
    bitsVal (l ++ [b]) = 2 * bitsVal l + b.toNat
  | [], b => by simp [bitsVal]
  | x :: xs, b => by
    simp only [List.cons_append, bitsVal, List.length_append, List.length_singleton,
      bitsVal_append_single xs b, pow_succ]
    ring

/-- The big-endian value of a reversed word is its value. -/
theorem bitsVal_reverse : ∀ l : List Bool, bitsVal l.reverse = val l
  | [] => rfl
  | b :: l => by
    rw [List.reverse_cons, bitsVal_append_single, bitsVal_reverse l, val_cons]
    ring

theorem val_replicate_false : ∀ z : ℕ, val (List.replicate z false) = 0
  | 0 => rfl
  | z + 1 => by simp [List.replicate_succ, val_replicate_false z]

/-- The first `m` bits of `h ++ 0^z` (`z ≥ m`) are the residue of `h` mod `2^m`. -/
theorem val_take_pad : ∀ (m : ℕ) (h : List Bool) (z : ℕ), m ≤ z →
    val ((h ++ List.replicate z false).take m) = val h % 2 ^ m
  | 0, h, z, _ => by simp [Nat.mod_one]
  | m + 1, [], z, hz => by
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [List.nil_append, List.replicate_succ, List.take_succ_cons, val_cons,
      show List.replicate z' false = [] ++ List.replicate z' false from rfl,
      val_take_pad m [] z' (by omega)]
    simp [val]
  | m + 1, b :: h, z, hz => by
    rw [List.cons_append, List.take_succ_cons, val_cons, val_take_pad m h z (by omega), val_cons,
      bit_add_two_mul_mod _ _ _ (by cases b <;> simp)]

theorem length_take_pad (m : ℕ) (h : List Bool) :
    ((h ++ List.replicate m false).take m).length = m := by
  rw [List.length_take, List.length_append, List.length_replicate]; omega

/-- **The adder**: `addTag m h y` is the carry sum of the reversed padded residues, reversed. -/
theorem addTag_eq_carry (m : ℕ) (h y : List Bool) :
    CarterWegman.addTag m h y =
      (carryOp addBit ((h ++ List.replicate m false).take m).reverse
        ((y ++ List.replicate m false).take m).reverse).2.reverse := by
  set A := ((h ++ List.replicate m false).take m).reverse with hA
  set B := ((y ++ List.replicate m false).take m).reverse with hB
  have lA : A.length = m := by rw [hA, List.length_reverse, length_take_pad]
  have lB : B.length = m := by rw [hB, List.length_reverse, length_take_pad]
  have lS : (carryOp addBit A B).2.reverse.length = m := by
    rw [List.length_reverse, length_carryOp, lA]
  have hv : val (carryOp addBit A B).2.reverse = (val h + val y) % 2 ^ m := by
    rw [← bitsVal_reverse, List.reverse_reverse, bitsVal_add A B (by rw [lA, lB]), lA, hA, hB,
      bitsVal_reverse, bitsVal_reverse, val_take_pad m h m le_rfl, val_take_pad m y m le_rfl,
      ← Nat.add_mod]
  rw [CarterWegman.addTag, CarterWegman.wordVal_eq_val, CarterWegman.wordVal_eq_val]
  conv_rhs => rw [← toBits_val (carryOp addBit A B).2.reverse, lS, hv]
  exact (toBits_mod m _).symm

/-! ### Reversal -/

/-- `o := reverse (take n x) ++ o`, `x := drop n x`. -/
def revN {k : ℕ} (o x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (.prim (.consHead o x)) (.seq (.prim (.tail x)) (revN o x n))

theorem take_one_append_take_tail (l : List Bool) (n : ℕ) :
    l.take (n + 1) = l.take 1 ++ l.tail.take n := by
  cases l <;> simp

theorem run_revN {k : ℕ} {o x : Fin k} (hox : o ≠ x) : ∀ (n : ℕ) (s : Store k),
    run (revN o x n) s =
      Function.update (Function.update s o (((s x).take n).reverse ++ s o)) x ((s x).drop n)
  | 0, s => by
    funext i
    by_cases hi : i = x
    · subst hi; simp [revN]
    · by_cases ho : i = o
      · subst ho; simp [revN]
      · simp [revN, Function.update_apply, hi, ho]
  | n + 1, s => by
    rw [revN, run_seq, run_seq, run_prim, run_prim, run_revN hox n]
    funext i
    simp only [Prim.apply, Function.update_apply, if_neg hox, if_pos rfl, if_neg (Ne.symm hox)]
    by_cases hi : i = x
    · subst hi; simp [Ne.symm hox, List.drop_tail]
    · by_cases ho : i = o
      · subst ho
        simp only [if_neg hox, if_pos rfl]
        rw [take_one_append_take_tail (s x) n, List.reverse_append, List.append_assoc]
        cases s x <;> simp [List.drop_tail]
      · simp [hi, ho]

theorem lf_revN {k : ℕ} (o x : Fin k) : ∀ n, (revN o x n).LoopFree
  | 0 => by simp [revN, Prog.nop, Prog.LoopFree]
  | n + 1 => ⟨trivial, trivial, lf_revN o x n⟩

theorem cf_revN {k : ℕ} (o x : Fin k) : ∀ n, (revN o x n).CoinFree
  | 0 => by simp [revN, Prog.nop, Prog.CoinFree, Prog.coinFreeB]
  | n + 1 => by
    have := cf_revN o x n
    simp only [Prog.CoinFree] at this
    simp [revN, Prog.CoinFree, Prog.coinFreeB, this]

theorem pcount_revN {k : ℕ} (o x : Fin k) : ∀ n, pcount (revN o x n) = 2 * n + 1
  | 0 => by simp [revN, Prog.nop, pcount]
  | n + 1 => by simp only [revN, pcount, pcount_revN o x n]; ring

/-! ### The adder program -/

/-- **The adder**: append `addTag m (tape 24) (tape 25)` to tape `26` (scratch `30 … 33`). -/
def addP (m : ℕ) : Prog 42 :=
  .prim (.copy 30 24) ⨾ NumberKit.emitW 30 (List.replicate m false) ⨾ revN 32 30 m ⨾
    .prim (.clear 30) ⨾ .prim (.copy 31 25) ⨾ NumberKit.emitW 31 (List.replicate m false) ⨾
    revN 33 31 m ⨾ .prim (.clear 31) ⨾ .prim (.carry addBit 32 33) ⨾ revN 30 32 m ⨾
    NumberKit.moveN 26 30 m ⨾ .prim (.clear 30) ⨾ .prim (.clear 32) ⨾ .prim (.clear 33)

/-- One residue block: `dst := reverse (take m (src ++ 0^m))`, the scratch `a` blank after. -/
theorem run_blk {a src dst : Fin 42} (h1 : a ≠ src) (h2 : dst ≠ a) (h3 : dst ≠ src) (m : ℕ)
    (s : Store 42) (ha : s a = []) (hd : s dst = []) :
    run (.prim (.copy a src) ⨾ NumberKit.emitW a (List.replicate m false) ⨾ revN dst a m ⨾
      .prim (.clear a)) s =
      Function.update s dst ((s src ++ List.replicate m false).take m).reverse := by
  simp only [run_seq, run_prim, Prim.apply, NumberKit.run_emitW, run_revN h2]
  funext i
  by_cases hia : i = a
  · subst hia; simp [Function.update_apply, ha, Ne.symm h2]
  · by_cases hid : i = dst
    · subst hid; simp [Function.update_apply, hd, h2, h3]
    · simp [Function.update_apply, hia, hid]

theorem run_addP (m : ℕ) (s : Store 42) (h30 : s 30 = []) (h31 : s 31 = []) (h32 : s 32 = [])
    (h33 : s 33 = []) :
    run (addP m) s = Function.update s 26 (s 26 ++ CarterWegman.addTag m (s 24) (s 25)) := by
  have e1 := run_blk (a := 30) (src := 24) (dst := 32) (by decide) (by decide) (by decide) m s
    h30 h32
  set A := ((s 24 ++ List.replicate m false).take m).reverse with hA
  set s1 := Function.update s 32 A with hs1
  have e2 := run_blk (a := 31) (src := 25) (dst := 33) (by decide) (by decide) (by decide) m s1
    (by simp [hs1, h31]) (by simp [hs1, h33])
  have q25 : s1 25 = s 25 := by simp [hs1]
  rw [q25] at e2
  set B := ((s 25 ++ List.replicate m false).take m).reverse with hB
  set s2 := Function.update s1 33 B with hs2
  have hrun : run (addP m) s = run (.prim (.carry addBit 32 33) ⨾ revN 30 32 m ⨾
      NumberKit.moveN 26 30 m ⨾ .prim (.clear 30) ⨾ .prim (.clear 32) ⨾ .prim (.clear 33)) s2 := by
    rw [← e2, ← e1]; simp only [addP, run_seq]
  rw [hrun, addTag_eq_carry, ← hA, ← hB]
  have lS : (carryOp addBit A B).2.length = m := by
    rw [length_carryOp, hA, List.length_reverse, length_take_pad]
  simp only [run_seq, run_prim, Prim.apply, run_revN (show (30 : Fin 42) ≠ 32 by decide),
    NumberKit.run_moveN (show (26 : Fin 42) ≠ 30 by decide)]
  have t32 : s2 32 = A := by simp [hs2, hs1]
  have t33 : s2 33 = B := by simp [hs2]
  have t30 : s2 30 = [] := by simp [hs2, hs1, h30]
  have t26 : s2 26 = s 26 := by simp [hs2, hs1]
  funext i
  by_cases i30 : i = 30
  · subst i30; simp [Function.update_apply, h30]
  · by_cases i32 : i = 32
    · subst i32; simp [Function.update_apply, h32]
    · by_cases i33 : i = 33
      · subst i33; simp [Function.update_apply, h33]
      · by_cases i26 : i = 26
        · subst i26
          simp [Function.update_apply, t32, t33, t30, t26, lS, List.take_of_length_le]
        · simp [Function.update_apply, i30, i32, i33, i26, hs2, hs1]

theorem lf_addP (m : ℕ) : (addP m).LoopFree :=
  ⟨trivial, DHM.lf_emitW _ _, lf_revN _ _ _, trivial, trivial, DHM.lf_emitW _ _, lf_revN _ _ _,
    trivial, trivial, lf_revN _ _ _, lf_moveN _ _ _, trivial, trivial, trivial⟩

theorem cf_addP (m : ℕ) : (addP m).CoinFree := by
  have h1 := NumberKit.coinFree_emitW (30 : Fin 42) (List.replicate m false)
  have h2 := NumberKit.coinFree_emitW (31 : Fin 42) (List.replicate m false)
  have h3 := NumberKit.coinFree_moveN (26 : Fin 42) 30 m
  have r1 := cf_revN (32 : Fin 42) 30 m
  have r2 := cf_revN (33 : Fin 42) 31 m
  have r3 := cf_revN (30 : Fin 42) 32 m
  simp only [Prog.CoinFree] at *
  simp [addP, Prog.coinFreeB, h1, h2, h3, r1, r2, r3]

theorem pcount_addP (m : ℕ) : pcount (addP m) = 10 * m + 14 := by
  simp only [addP, pcount, DHM.pcount_emitW, pcount_revN, pcount_moveN, List.length_replicate]
  ring

end Foundations.CWA
