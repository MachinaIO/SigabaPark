import Definitions.Def_Foundations_Impl_GGM_HMGstar
import Definitions.Def_Foundations_EtM_CPARed
import Definitions.Def_Foundations_Impl_GGM_RoutineMach
import SigabaNeoStd.Machines.Prog.Lookup

/-!
# The GGM handler machine (Theorem 4.10), part 2: the table program

The deterministic tape program `d1P` (`Prog 42`) of the closed handler machine: on
`encodeTuple [C, es]` with `es = encRSt st = ⟨1^ω, 1^i, r, 1^cap, ⟨encE e₁, …⟩⟩` it

1. parses `C` and the five components of `es` (`rdN`), keeping a copy of `es`;
2. computes the node `u = C.take (min ω (ℓ + 1))` (a loop of `ℓ + 1` unrolled steps);
3. scans the table (`N` unrolled steps, one entry each): the first entry with node `u` gives the
   flag `found` and its value `(isSeed, word)`; the entries are counted in unary, and `1^cap`,
   `1^i` lose one bit per entry;
4. outputs `frame info ++ frame es` with the bounded word
   `info = ⟨C, 1^ω, found, [isSeed], word, [|T| < cap], [|T| < i], [|T| = i], r⟩`.

`run_d1P` gives its result in closed form (`d1Out`); the lookup is `GGM.lookV`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.GGMHM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.GGM
open Foundations.ElGamalM Foundations.EtMR

/-! ### Stage A: parse -/

/-- Stage A: `C` onto `1`, `es` onto `2` (copy on `40`), its components onto `3 … 7`. -/
def pA (B : ℕ) : Prog 42 :=
  rdN 1 0 8 B ⨾ rdN 2 0 8 B ⨾ .prim (.copy 40 2) ⨾ rdN 3 2 8 B ⨾ rdN 4 2 8 B ⨾ rdN 5 2 8 B ⨾
    rdN 6 2 8 B ⨾ rdN 7 2 8 B

/-- The store after stage A. -/
def sA (C es W I R CAP TB : List Bool) : Store 42 := fun j =>
  if j = 1 then C else if j = 40 then es else if j = 3 then W else if j = 4 then I
  else if j = 5 then R else if j = 6 then CAP else if j = 7 then TB else []

theorem run_pA (B : ℕ) (C W I R CAP TB : List Bool)
    (hC : C.length < B) (hE : (encodeTuple [W, I, R, CAP, TB]).length < B) :
    run (pA B) (inputStore 0 (encodeTuple [C, encodeTuple [W, I, R, CAP, TB]])) =
      sA C (encodeTuple [W, I, R, CAP, TB]) W I R CAP TB := by
  set es := encodeTuple [W, I, R, CAP, TB] with hes
  have hW : W.length < B := by
    have := hE; rw [hes, GGM.length_encodeTuple'] at this; simp at this; omega
  have hI : I.length < B := by
    have := hE; rw [hes, GGM.length_encodeTuple'] at this; simp at this; omega
  have hR : R.length < B := by
    have := hE; rw [hes, GGM.length_encodeTuple'] at this; simp at this; omega
  have hCA : CAP.length < B := by
    have := hE; rw [hes, GGM.length_encodeTuple'] at this; simp at this; omega
  have hT : TB.length < B := by
    have := hE; rw [hes, GGM.length_encodeTuple'] at this; simp at this; omega
  simp only [pA, run_seq]
  rw [run_rdN (o := 1) (x := 0) (d := 8) (by decide) (by decide) (by decide) C (MultiTapeTM.frame es) B _
    (by simp [inputStore, encodeTuple_cons, encodeTuple_nil]) (by simp [inputStore]) hC]
  rw [run_rdN (o := 2) (x := 0) (d := 8) (by decide) (by decide) (by decide) es [] B _
    (by simp) (by simp [inputStore]) hE]
  rw [run_prim]
  rw [run_rdN (o := 3) (x := 2) (d := 8) (by decide) (by decide) (by decide) W
    (encodeTuple [I, R, CAP, TB]) B _ (by simp [Prim.apply, inputStore, hes, encodeTuple_cons])
    (by simp [Prim.apply, inputStore]) hW]
  rw [run_rdN (o := 4) (x := 2) (d := 8) (by decide) (by decide) (by decide) I
    (encodeTuple [R, CAP, TB]) B _ (by simp [encodeTuple_cons]) (by simp [Prim.apply, inputStore]) hI]
  rw [run_rdN (o := 5) (x := 2) (d := 8) (by decide) (by decide) (by decide) R
    (encodeTuple [CAP, TB]) B _ (by simp [encodeTuple_cons]) (by simp [Prim.apply, inputStore]) hR]
  rw [run_rdN (o := 6) (x := 2) (d := 8) (by decide) (by decide) (by decide) CAP
    (encodeTuple [TB]) B _ (by simp [encodeTuple_cons]) (by simp [Prim.apply, inputStore]) hCA]
  rw [run_rdN (o := 7) (x := 2) (d := 8) (by decide) (by decide) (by decide) TB
    [] B _ (by simp [encodeTuple_cons, encodeTuple_nil]) (by simp [Prim.apply, inputStore]) hT]
  funext j
  simp only [sA, Function.update_apply, Prim.apply, inputStore]
  fin_cases j <;> rfl

/-! ### Stage B: the node -/

/-- One step of the node loop: if `1^ω` (on `11`) is not exhausted, move one bit of `C` (on `9`)
to the node (on `10`). -/
def takeStep : Prog 42 :=
  .ifBlank 11 (Prog.nop 9) (.prim (.snocHead 10 9) ⨾ .prim (.tail 9) ⨾ .prim (.tail 11))

/-- `m` steps. -/
def takeL : ℕ → Prog 42
  | 0 => Prog.nop 9
  | m + 1 => takeStep ⨾ takeL m

theorem run_takeL : ∀ (m : ℕ) (s : Store 42),
    run (takeL m) s = Function.update (Function.update (Function.update s
      10 (s 10 ++ (s 9).take (min m (s 11).length))) 9 ((s 9).drop (min m (s 11).length)))
      11 ((s 11).drop (min m (s 11).length))
  | 0, s => by
    simp only [takeL, run_nop, Nat.zero_min, List.take_zero, List.append_nil, List.drop_zero,
      Function.update_eq_self]
  | m + 1, s => by
    rw [takeL, run_seq, takeStep, run_ifBlank]
    by_cases h : s 11 = []
    · rw [if_pos h, run_nop, run_takeL m s, h]
      simp
    · rw [if_neg h]
      obtain ⟨b, r, hr⟩ : ∃ b r, s 11 = b :: r := by
        cases h' : s 11 with
        | nil => exact absurd h' h
        | cons b r => exact ⟨b, r, rfl⟩
      simp only [run_seq, run_prim, Prim.apply]
      rw [run_takeL m]
      funext j
      simp only [Function.update_apply, hr, List.length_cons, List.tail_cons]
      have hmin : min (m + 1) (r.length + 1) = min m r.length + 1 := by omega
      rw [hmin]
      by_cases j11 : j = 11
      · subst j11; simp
      · by_cases j9 : j = 9
        · subst j9; simp [List.drop_drop, List.tail_drop, add_comm]
        · by_cases j10 : j = 10
          · subst j10
            simp only [if_true, show (10 : Fin 42) ≠ 11 by decide, show (10 : Fin 42) ≠ 9 by decide,
              if_false, List.append_assoc]
            congr 1
            cases s 9 with
            | nil => simp
            | cons a l => simp [List.take_succ_cons]
          · simp [j11, j9, j10]

theorem lf_takeL : ∀ m, (takeL m).LoopFree
  | 0 => by simp [takeL, Prog.nop, Prog.LoopFree]
  | m + 1 => ⟨⟨by simp [Prog.nop, Prog.LoopFree], trivial, trivial, trivial⟩, lf_takeL m⟩

theorem cf_takeL : ∀ m, (takeL m).CoinFree
  | 0 => rfl
  | m + 1 => by
    have := cf_takeL m
    simp only [Prog.CoinFree] at this
    simp [takeL, takeStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop, this]

theorem pcount_takeL : ∀ m, pcount (takeL m) = 5 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [takeL, takeStep, pcount, Prog.nop, pcount_takeL m]; ring

/-- Stage B: `C` copied onto `9`, `1^ω` onto `11`, then `ℓ + 1` node steps. -/
def pB (m : ℕ) : Prog 42 := .prim (.copy 9 1) ⨾ .prim (.copy 11 3) ⨾ takeL m

/-! ### Stage C: the scan of the table -/

/-- The reading part of one entry: the entry `⟨u', [b], v'⟩` onto `14`, `15`, `16`, the match
flag `[u' = u]` onto `17`. -/
def bodyA (Be : ℕ) : Prog 42 :=
  rdN 13 12 8 Be ⨾ rdN 14 13 8 Be ⨾ rdN 15 13 8 Be ⨾ rdN 16 13 8 Be ⨾ .prim (.eq 14 10 17)

/-- The updating part of one entry. -/
def bodyB : Prog 42 :=
  .ifBlank 18 (.ifBit 17 (.prim (.snoc 18 true) ⨾ .prim (.copy 19 15) ⨾ .prim (.copy 20 16))
      (Prog.nop 18)) (Prog.nop 18) ⨾
    .prim (.snoc 21 true) ⨾ .prim (.tail 22) ⨾ .prim (.tail 23) ⨾ .prim (.clear 14) ⨾
    .prim (.clear 15) ⨾ .prim (.clear 16) ⨾ .prim (.clear 17)

/-- One entry of the scan. -/
def body (Be : ℕ) : Prog 42 := .ifBlank 12 (Prog.nop 12) (bodyA Be ⨾ bodyB)

/-- `m` entries. -/
def scanL (Be : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 12
  | m + 1 => body Be ⨾ scanL Be m

/-- The effect of one entry `e` (the rest of the table `rest`). -/
def bodyEff (s : Store 42) (e : List Bool × (Bool × List Bool)) (rest : List Bool) : Store 42 :=
  if s 18 = [] ∧ e.1 = s 10 then
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s 12 rest) 21 (s 21 ++ [true])) 22 (s 22).tail) 23
      (s 23).tail) 18 [true]) 19 [e.2.1]) 20 e.2.2
  else Function.update (Function.update (Function.update (Function.update s 12 rest)
    21 (s 21 ++ [true])) 22 (s 22).tail) 23 (s 23).tail

/-- The bound of the entries. -/
def EntOK (Be : ℕ) (e : List Bool × (Bool × List Bool)) : Prop := (encE e).length < Be

theorem run_bodyA (Be : ℕ) (s : Store 42) (e : List Bool × (Bool × List Bool)) (rest : List Bool)
    (h12 : s 12 = MultiTapeTM.frame (encE e) ++ rest) (h8 : s 8 = []) (h13 : s 13 = [])
    (h14 : s 14 = []) (h15 : s 15 = []) (h16 : s 16 = []) (he : EntOK Be e) :
    run (bodyA Be) s = Function.update (Function.update (Function.update (Function.update
      (Function.update s 12 rest) 14 e.1) 15 [e.2.1]) 16 e.2.2) 17 [decide (e.1 = s 10)] := by
  have hl : (encE e).length = 2 * e.1.length + 2 * 1 + 2 * e.2.2.length + 3 := by
    rw [encE, GGM.length_encodeTuple']; simp; ring
  unfold EntOK at he
  simp only [bodyA, run_seq]
  rw [run_rdN (o := 13) (x := 12) (d := 8) (by decide) (by decide) (by decide) (encE e) rest Be _
    h12 h8 he]
  rw [run_rdN (o := 14) (x := 13) (d := 8) (by decide) (by decide) (by decide) e.1
    (encodeTuple [[e.2.1], e.2.2]) Be _ (by simp [h13, encE, encodeTuple_cons])
    (by simp [h8]) (by omega)]
  rw [run_rdN (o := 15) (x := 13) (d := 8) (by decide) (by decide) (by decide) [e.2.1]
    (encodeTuple [e.2.2]) Be _ (by simp [encodeTuple_cons]) (by simp [h8]) (by simp; omega)]
  rw [run_rdN (o := 16) (x := 13) (d := 8) (by decide) (by decide) (by decide) e.2.2
    [] Be _ (by simp [encodeTuple_cons, encodeTuple_nil]) (by simp [h8]) (by omega)]
  rw [run_prim]
  funext j
  simp only [Prim.apply, Function.update_apply]
  fin_cases j <;> simp [h8, h13, h14, h15, h16]

theorem run_body (Be : ℕ) (s : Store 42) (e : List Bool × (Bool × List Bool)) (rest : List Bool)
    (h12 : s 12 = MultiTapeTM.frame (encE e) ++ rest) (h8 : s 8 = []) (h13 : s 13 = [])
    (h14 : s 14 = []) (h15 : s 15 = []) (h16 : s 16 = []) (h17 : s 17 = []) (he : EntOK Be e) :
    run (body Be) s = bodyEff s e rest := by
  rw [body, run_ifBlank, if_neg (by rw [h12]; simp [MultiTapeTM.frame]), run_seq,
    run_bodyA Be s e rest h12 h8 h13 h14 h15 h16 he]
  simp only [bodyB, run_seq, run_ifBlank, run_ifBit, run_prim, run_nop]
  unfold bodyEff
  by_cases hc : s 18 = [] ∧ e.1 = s 10
  · rw [if_pos hc]
    rw [if_pos (by simp [Function.update_apply, hc.1]), if_pos (by simp [hd, hc.2])]
    funext j
    simp only [Prim.apply, Function.update_apply]
    fin_cases j <;> simp [h13, h14, h15, h16, h17, hc.1]
  · rw [if_neg hc]
    by_cases h18 : s 18 = []
    · have h10 : ¬ e.1 = s 10 := fun h => hc ⟨h18, h⟩
      rw [if_pos (by simp [Function.update_apply, h18]), if_neg (by simp [hd, h10])]
      funext j
      simp only [Prim.apply, Function.update_apply]
      fin_cases j <;> simp [h13, h14, h15, h16, h17]
    · rw [if_neg (by simp [Function.update_apply, h18])]
      funext j
      simp only [Prim.apply, Function.update_apply]
      fin_cases j <;> simp [h13, h14, h15, h16, h17]

/-- The effect of the scan of the entries `L`. -/
def scanEff : Store 42 → List (List Bool × (Bool × List Bool)) → Store 42
  | s, [] => s
  | s, e :: L => scanEff (bodyEff s e (encodeTuple (L.map encE))) L

theorem bodyEff_other (s : Store 42) (e : List Bool × (Bool × List Bool)) (rest : List Bool)
    (j : Fin 42) (h12 : j ≠ 12) (h18 : j ≠ 18) (h19 : j ≠ 19) (h20 : j ≠ 20) (h21 : j ≠ 21)
    (h22 : j ≠ 22) (h23 : j ≠ 23) : bodyEff s e rest j = s j := by
  unfold bodyEff
  split_ifs <;> simp [Function.update_apply, h12, h18, h19, h20, h21, h22, h23]

theorem scanEff_other : ∀ (L : List (List Bool × (Bool × List Bool))) (s : Store 42) (j : Fin 42),
    j ≠ 12 → j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 21 → j ≠ 22 → j ≠ 23 → scanEff s L j = s j
  | [], s, j, _, _, _, _, _, _, _ => rfl
  | e :: L, s, j, h12, h18, h19, h20, h21, h22, h23 => by
    rw [scanEff, scanEff_other L _ j h12 h18 h19 h20 h21 h22 h23,
      bodyEff_other s e _ j h12 h18 h19 h20 h21 h22 h23]

theorem run_scanL (Be : ℕ) : ∀ (m : ℕ) (L : List (List Bool × (Bool × List Bool))) (s : Store 42),
    L.length ≤ m → s 12 = encodeTuple (L.map encE) → s 8 = [] → s 13 = [] → s 14 = [] →
    s 15 = [] → s 16 = [] → s 17 = [] → (∀ e ∈ L, EntOK Be e) →
    run (scanL Be m) s = scanEff s L
  | 0, L, s, hL, _, _, _, _, _, _, _, _ => by
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [scanL, scanEff]
  | m + 1, [], s, _, h12, _, _, _, _, _, _, _ => by
    rw [scanL, run_seq, body, run_ifBlank, if_pos (by simpa [encodeTuple] using h12), run_nop,
      run_scanL Be m [] s (by simp) h12 (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by simp)]
  | m + 1, e :: L, s, hL, h12, h8, h13, h14, h15, h16, h17, he => by
    rw [scanL, run_seq, run_body Be s e (encodeTuple (L.map encE))
      (by rw [h12]; rfl) h8 h13 h14 h15 h16 h17 (he e (List.mem_cons_self ..)), scanEff]
    have o := fun j h12 h18 h19 h20 h21 h22 h23 =>
      bodyEff_other s e (encodeTuple (L.map encE)) j h12 h18 h19 h20 h21 h22 h23
    exact run_scanL Be m L _ (by simp at hL; omega)
      (by unfold bodyEff; split_ifs <;> simp [Function.update_apply])
      (by rw [o] <;> first | exact h8 | decide) (by rw [o] <;> first | exact h13 | decide)
      (by rw [o] <;> first | exact h14 | decide) (by rw [o] <;> first | exact h15 | decide)
      (by rw [o] <;> first | exact h16 | decide) (by rw [o] <;> first | exact h17 | decide)
      (fun e' he' => he e' (List.mem_cons_of_mem _ he'))

theorem scanEff_21 : ∀ (L : List (List Bool × (Bool × List Bool))) (s : Store 42),
    scanEff s L 21 = s 21 ++ List.replicate L.length true
  | [], s => by simp [scanEff]
  | e :: L, s => by
    rw [scanEff, scanEff_21 L]
    have : bodyEff s e (encodeTuple (L.map encE)) 21 = s 21 ++ [true] := by
      unfold bodyEff; split_ifs <;> simp [Function.update_apply]
    rw [this, List.length_cons, List.replicate_succ, List.append_assoc]
    rfl

theorem scanEff_22 : ∀ (L : List (List Bool × (Bool × List Bool))) (s : Store 42),
    scanEff s L 22 = (s 22).drop L.length
  | [], s => by simp [scanEff]
  | e :: L, s => by
    rw [scanEff, scanEff_22 L]
    unfold bodyEff
    split_ifs <;> simp [Function.update_apply, List.drop_drop, List.tail_drop, add_comm]

theorem scanEff_23 : ∀ (L : List (List Bool × (Bool × List Bool))) (s : Store 42),
    scanEff s L 23 = (s 23).drop L.length
  | [], s => by simp [scanEff]
  | e :: L, s => by
    rw [scanEff, scanEff_23 L]
    unfold bodyEff
    split_ifs <;> simp [Function.update_apply, List.drop_drop, List.tail_drop, add_comm]

theorem scanEff_found : ∀ (L : List (List Bool × (Bool × List Bool))) (s : Store 42),
    s 18 ≠ [] → scanEff s L 18 = s 18 ∧ scanEff s L 19 = s 19 ∧ scanEff s L 20 = s 20
  | [], s, _ => by simp [scanEff]
  | e :: L, s, h => by
    rw [scanEff]
    have hb : bodyEff s e (encodeTuple (L.map encE)) 18 = s 18 ∧
        bodyEff s e (encodeTuple (L.map encE)) 19 = s 19 ∧
        bodyEff s e (encodeTuple (L.map encE)) 20 = s 20 := by
      unfold bodyEff; rw [if_neg (fun hc => h hc.1)]; simp [Function.update_apply]
    obtain ⟨a, b, c⟩ := scanEff_found L (bodyEff s e (encodeTuple (L.map encE)))
      (by rw [hb.1]; exact h)
    exact ⟨a.trans hb.1, b.trans hb.2.1, c.trans hb.2.2⟩

theorem scanEff_10 (L : List (List Bool × (Bool × List Bool))) (s : Store 42) :
    scanEff s L 10 = s 10 := scanEff_other L s 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

theorem scanEff_lookup : ∀ (L : List (List Bool × (Bool × List Bool))) (s : Store 42),
    s 18 = [] →
    (scanEff s L 18, scanEff s L 19, scanEff s L 20) = match lookV L (s 10) with
      | some v => ([true], [v.1], v.2)
      | none => ([], s 19, s 20)
  | [], s, h => by simp [scanEff, lookV, h]
  | e :: L, s, h => by
    rw [scanEff]
    by_cases hm : e.1 = s 10
    · have hl : lookV (e :: L) (s 10) = some e.2 := by simp [lookV, List.find?_cons, hm]
      rw [hl]
      have hb : bodyEff s e (encodeTuple (L.map encE)) 18 = [true] := by
        unfold bodyEff; rw [if_pos ⟨h, hm⟩]; simp [Function.update_apply]
      obtain ⟨a, b, c⟩ := scanEff_found L (bodyEff s e (encodeTuple (L.map encE)))
        (by rw [hb]; simp)
      rw [a, b, c]
      unfold bodyEff; rw [if_pos ⟨h, hm⟩]; simp [Function.update_apply]
    · have hl : lookV (e :: L) (s 10) = lookV L (s 10) := by simp [lookV, List.find?_cons, hm]
      rw [hl]
      have hb : bodyEff s e (encodeTuple (L.map encE)) =
          Function.update (Function.update (Function.update (Function.update s 12
            (encodeTuple (L.map encE))) 21 (s 21 ++ [true])) 22 (s 22).tail) 23 (s 23).tail := by
        unfold bodyEff; rw [if_neg (fun hc => hm hc.2)]
      rw [hb]
      have := scanEff_lookup L (Function.update (Function.update (Function.update (Function.update s
        12 (encodeTuple (L.map encE))) 21 (s 21 ++ [true])) 22 (s 22).tail) 23 (s 23).tail)
        (by simp [Function.update_apply, h])
      simp only [Function.update_apply] at this
      simpa using this

theorem lf_body (Be : ℕ) : (body Be).LoopFree :=
  ⟨by simp [Prog.nop, Prog.LoopFree],
    ⟨lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, trivial⟩,
    ⟨⟨⟨trivial, trivial, trivial⟩, by simp [Prog.nop, Prog.LoopFree]⟩,
      by simp [Prog.nop, Prog.LoopFree]⟩, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩

theorem lf_scanL (Be : ℕ) : ∀ m, (scanL Be m).LoopFree
  | 0 => by simp [scanL, Prog.nop, Prog.LoopFree]
  | m + 1 => ⟨lf_body Be, lf_scanL Be m⟩

theorem cf_body (Be : ℕ) : (body Be).CoinFree := by
  have h1 := cf_rdN (13 : Fin 42) 12 8 Be
  have h2 := cf_rdN (14 : Fin 42) 13 8 Be
  have h3 := cf_rdN (15 : Fin 42) 13 8 Be
  have h4 := cf_rdN (16 : Fin 42) 13 8 Be
  simp only [Prog.CoinFree] at h1 h2 h3 h4
  simp [body, bodyA, bodyB, Prog.CoinFree, Prog.coinFreeB, Prog.nop, h1, h2, h3, h4]

theorem cf_scanL (Be : ℕ) : ∀ m, (scanL Be m).CoinFree
  | 0 => rfl
  | m + 1 => by
    have h1 := cf_body Be
    have h2 := cf_scanL Be m
    simp only [Prog.CoinFree] at h1 h2
    simp [scanL, Prog.CoinFree, Prog.coinFreeB, h1, h2]

theorem pcount_body (Be : ℕ) : pcount (body Be) = 32 * Be + 25 := by
  simp only [body, bodyA, bodyB, pcount, Prog.nop, pcount_rdN]; ring

theorem pcount_scanL (Be : ℕ) : ∀ m, pcount (scanL Be m) = m * (32 * Be + 25) + 1
  | 0 => by simp [scanL, pcount, Prog.nop]
  | m + 1 => by simp only [scanL, pcount, pcount_body, pcount_scanL Be m]; ring

/-- Stage C: copies of the table, of `1^cap` and of `1^i`, then the scan. -/
def pC (Be m : ℕ) : Prog 42 :=
  .prim (.copy 12 7) ⨾ .prim (.copy 22 6) ⨾ .prim (.copy 23 4) ⨾ scanL Be m

/-! ### Stage D: the output -/

/-- The flag word of a proposition. -/
def fl (P : Prop) [Decidable P] : List Bool := if P then [true] else []

/-- Frame the listed tapes, in order, onto `o`. -/
def frmL (o : Fin 42) (n : ℕ) : List (Fin 42) → Prog 42
  | [] => Prog.nop o
  | a :: as => frmN o a n ⨾ frmL o n as

theorem run_frmL (o : Fin 42) (n : ℕ) : ∀ (as : List (Fin 42)) (s : Store 42),
    as.Nodup → o ∉ as → (∀ a ∈ as, (s a).length ≤ n) →
    run (frmL o n as) s o = s o ++ encodeTuple (as.map s)
  | [], s, _, _, _ => by simp [frmL, encodeTuple_nil]
  | a :: as, s, hnd, ho, hl => by
    have hoa : o ≠ a := fun h => ho (h ▸ List.mem_cons_self ..)
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    rw [frmL, run_seq, run_frmN hoa n s (hl a (List.mem_cons_self ..)),
      run_frmL o n as _ (List.nodup_cons.mp hnd).2 (fun h => ho (List.mem_cons_of_mem _ h))
        (fun b hb => by
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          have hbo : b ≠ o := fun h => ho (h ▸ List.mem_cons_of_mem _ hb)
          simp [Function.update_apply, hba, hbo]; exact hl b (List.mem_cons_of_mem _ hb))]
    have hm : as.map (Function.update (Function.update s o (s o ++ MultiTapeTM.frame (s a))) a []) =
        as.map s := by
      apply List.map_congr_left
      intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hbo : b ≠ o := fun h => ho (h ▸ List.mem_cons_of_mem _ hb)
      simp [Function.update_apply, hba, hbo]
    rw [hm]
    simp [Function.update_apply, hoa, encodeTuple_cons]

theorem lf_frmL (o : Fin 42) (n : ℕ) : ∀ as, (frmL o n as).LoopFree
  | [] => by simp [frmL, Prog.nop, Prog.LoopFree]
  | _ :: as => ⟨lf_frmN _ _ _, lf_frmL o n as⟩

theorem cf_frmL (o : Fin 42) (n : ℕ) : ∀ as, (frmL o n as).CoinFree
  | [] => rfl
  | a :: as => cf_seq2 (cf_frmN _ _ _) (cf_frmL o n as)

theorem pcount_frmL (o : Fin 42) (n : ℕ) : ∀ as, pcount (frmL o n as) = as.length * (5 * n + 2) + 1
  | [] => by simp [frmL, pcount, Prog.nop]
  | a :: as => by simp only [frmL, pcount, pcount_frmN, pcount_frmL o n as, List.length_cons]; ring

/-- The flags. -/
def pD1 : Prog 42 :=
  .prim (.eq 21 4 27) ⨾ .ifBlank 22 (Prog.nop 25) (.prim (.snoc 25 true)) ⨾
    .ifBlank 23 (Prog.nop 26) (.prim (.snoc 26 true))

theorem run_pD1 (s : Store 42) (h25 : s 25 = []) (h26 : s 26 = []) :
    run pD1 s = Function.update (Function.update (Function.update s 27 [decide (s 21 = s 4)])
      25 (fl (s 22 ≠ []))) 26 (fl (s 23 ≠ [])) := by
  simp only [pD1, run_seq, run_prim, run_ifBlank, run_nop, Prim.apply]
  funext j
  by_cases h22 : s 22 = [] <;> by_cases h23 : s 23 = [] <;>
    simp [Function.update_apply, h22, h23, fl, h25, h26] <;>
    split_ifs <;> simp_all

/-- The tapes of `info`. -/
def infoTapes : List (Fin 42) := [1, 3, 18, 19, 20, 25, 26, 27, 5]

/-- Stage D. -/
def pD (B : ℕ) : Prog 42 := pD1 ⨾ frmL 24 B infoTapes ⨾ frmL 41 B [24, 40]

theorem run_frmL_other (o : Fin 42) (n : ℕ) : ∀ (as : List (Fin 42)) (s : Store 42) (j : Fin 42),
    j ≠ o → j ∉ as → run (frmL o n as) s j = s j
  | [], s, j, _, _ => by simp [frmL]
  | a :: as, s, j, hjo, hja => by
    rw [frmL, run_seq, run_frmL_other o n as _ j hjo (fun h => hja (List.mem_cons_of_mem _ h))]
    exact run_of_preserves _ (lf_frmN o a n)
      (frmN_preserves hjo (fun h => hja (h ▸ List.mem_cons_self ..)) n) s

/-! ### The table program -/

/-- **The table program.** -/
def d1P (B Be m L1 : ℕ) : Prog 42 := pA B ⨾ pB L1 ⨾ pC Be m ⨾ pD B

/-- The node read by the program. -/
def nodeOf (L1 : ℕ) (C W : List Bool) : List Bool := C.take (min L1 W.length)

/-- **The bounded word `info`.** -/
def infoOf (L1 : ℕ) (C W I R CAP : List Bool) (T : VTable) : List Bool :=
  encodeTuple [C, W,
    (match lookV T (nodeOf L1 C W) with | some _ => [true] | none => []),
    (match lookV T (nodeOf L1 C W) with | some v => [v.1] | none => []),
    (match lookV T (nodeOf L1 C W) with | some v => v.2 | none => []),
    fl (CAP.drop T.length ≠ []), fl (I.drop T.length ≠ []),
    [decide (List.replicate T.length true = I)], R]

theorem lookV_len (Be : ℕ) (T : VTable) (u : List Bool) (hT : ∀ e ∈ T, EntOK Be e) :
    (match lookV T u with | some v => v.2 | none => []).length < Be + 1 := by
  rcases h : lookV T u with _ | v
  · simp
  · have hm := hT _ (lookV_mem h)
    unfold EntOK at hm
    simp only [encE, GGM.length_encodeTuple'] at hm
    simp at hm ⊢
    omega

/-- The store after stage B. -/
def sB (C es W I R CAP TB u c9 c11 : List Bool) : Store 42 := fun j =>
  if j = 1 then C else if j = 40 then es else if j = 3 then W else if j = 4 then I
  else if j = 5 then R else if j = 6 then CAP else if j = 7 then TB else if j = 10 then u
  else if j = 9 then c9 else if j = 11 then c11 else []

theorem run_pB (L1 : ℕ) (C es W I R CAP TB : List Bool) :
    run (pB L1) (sA C es W I R CAP TB) = sB C es W I R CAP TB (C.take (min L1 W.length))
      (C.drop (min L1 W.length)) (W.drop (min L1 W.length)) := by
  simp only [pB, run_seq, run_prim, Prim.apply]
  rw [run_takeL]
  funext j
  simp only [Function.update_apply, sA, sB]
  fin_cases j <;> simp

/-- **Stage D on a store**: the output tape gets `encodeTuple [info, es]`. -/
theorem run_pD (B : ℕ) (S : Store 42) (hB : 1 ≤ B) (h24 : S 24 = []) (h25 : S 25 = []) (h26 : S 26 = [])
    (h41 : S 41 = []) (hl : ∀ a ∈ infoTapes, (S a).length ≤ B) (h40 : (S 40).length ≤ B)
    (hinfo : (encodeTuple [S 1, S 3, S 18, S 19, S 20, fl (S 22 ≠ []), fl (S 23 ≠ []),
      [decide (S 21 = S 4)], S 5]).length ≤ B) :
    run (pD B) S 41 = encodeTuple [encodeTuple [S 1, S 3, S 18, S 19, S 20, fl (S 22 ≠ []),
      fl (S 23 ≠ []), [decide (S 21 = S 4)], S 5], S 40] := by
  simp only [pD, run_seq]
  rw [run_pD1 S h25 h26]
  set S1 := Function.update (Function.update (Function.update S 27 [decide (S 21 = S 4)])
    25 (fl (S 22 ≠ []))) 26 (fl (S 23 ≠ [])) with hS1
  have e1 : S1 1 = S 1 := by simp [hS1, Function.update_apply]
  have e3 : S1 3 = S 3 := by simp [hS1, Function.update_apply]
  have e5 : S1 5 = S 5 := by simp [hS1, Function.update_apply]
  have e18 : S1 18 = S 18 := by simp [hS1, Function.update_apply]
  have e19 : S1 19 = S 19 := by simp [hS1, Function.update_apply]
  have e20 : S1 20 = S 20 := by simp [hS1, Function.update_apply]
  have e24 : S1 24 = [] := by simp [hS1, Function.update_apply, h24]
  have e25 : S1 25 = fl (S 22 ≠ []) := by simp [hS1, Function.update_apply]
  have e26 : S1 26 = fl (S 23 ≠ []) := by simp [hS1, Function.update_apply]
  have e27 : S1 27 = [decide (S 21 = S 4)] := by simp [hS1, Function.update_apply]
  have e40 : S1 40 = S 40 := by simp [hS1, Function.update_apply]
  have e41 : S1 41 = [] := by simp [hS1, Function.update_apply, h41]
  have hmap : infoTapes.map S1 = [S 1, S 3, S 18, S 19, S 20, fl (S 22 ≠ []), fl (S 23 ≠ []),
      [decide (S 21 = S 4)], S 5] := by
    simp [infoTapes, e1, e3, e5, e18, e19, e20, e25, e26, e27]
  have hlS1 : ∀ a ∈ infoTapes, (S1 a).length ≤ B := by
    intro a ha
    simp only [infoTapes, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact hl 1 (by simp [infoTapes])
    · rw [e3]; exact hl 3 (by simp [infoTapes])
    · rw [e18]; exact hl 18 (by simp [infoTapes])
    · rw [e19]; exact hl 19 (by simp [infoTapes])
    · rw [e20]; exact hl 20 (by simp [infoTapes])
    · rw [e25]; unfold fl; split_ifs <;> simp <;> omega
    · rw [e26]; unfold fl; split_ifs <;> simp <;> omega
    · rw [e27]; simp; omega
    · rw [e5]; exact hl 5 (by simp [infoTapes])
  have h2 := run_frmL 24 B infoTapes S1 (by decide) (by decide) hlS1
  rw [e24, hmap, List.nil_append] at h2
  have h3 := run_frmL_other 24 B infoTapes S1 40 (by decide) (by decide)
  have h4 := run_frmL_other 24 B infoTapes S1 41 (by decide) (by decide)
  rw [run_frmL 41 B [24, 40] _ (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [h2]; exact hinfo
    · rw [h3, e40]; exact h40)]
  rw [h4, e41]
  simp only [List.map_cons, List.map_nil, List.nil_append]
  rw [h2, h3, e40]

/-- **The law of the table program**: the output tape holds `encodeTuple [info, es]`. -/
theorem run_d1P (B Be m L1 : ℕ) (C W I R CAP : List Bool) (T : VTable)
    (hBe : Be ≤ B) (hC : C.length < B)
    (hE : (encodeTuple [W, I, R, CAP, encodeTuple (T.map encE)]).length < B)
    (hT : ∀ e ∈ T, EntOK Be e) (hm : T.length ≤ m)
    (hinfo : (infoOf L1 C W I R CAP T).length ≤ B) :
    run (d1P B Be m L1)
        (inputStore 0 (encodeTuple [C, encodeTuple [W, I, R, CAP, encodeTuple (T.map encE)]])) 41 =
      encodeTuple [infoOf L1 C W I R CAP T, encodeTuple [W, I, R, CAP, encodeTuple (T.map encE)]] := by
  set es := encodeTuple [W, I, R, CAP, encodeTuple (T.map encE)] with hes
  have hlen := hE
  rw [hes, GGM.length_encodeTuple'] at hlen
  simp at hlen
  simp only [d1P, run_seq]
  rw [run_pA B C W I R CAP _ hC hE, run_pB]
  set u := C.take (min L1 W.length)
  set S0 := sB C es W I R CAP (encodeTuple (T.map encE)) u (C.drop (min L1 W.length))
    (W.drop (min L1 W.length)) with hS0
  simp only [pC, run_seq, run_prim, Prim.apply]
  set S1 := Function.update (Function.update (Function.update S0 12 (S0 7)) 22
    (Function.update S0 12 (S0 7) 6)) 23
    (Function.update (Function.update S0 12 (S0 7)) 22 (Function.update S0 12 (S0 7) 6) 4) with hS1
  have f : ∀ j : Fin 42, S1 j = if j = 12 then encodeTuple (T.map encE) else if j = 22 then CAP
      else if j = 23 then I else S0 j := by
    intro j; simp only [hS1, Function.update_apply, hS0]
    fin_cases j <;> rfl
  rw [run_scanL Be m T S1 hm (by rw [f]; rfl) (by rw [f]; rfl) (by rw [f]; rfl) (by rw [f]; rfl)
    (by rw [f]; rfl) (by rw [f]; rfl) (by rw [f]; rfl) hT]
  set S := scanEff S1 T with hS
  have o : ∀ j : Fin 42, j ≠ 12 → j ≠ 18 → j ≠ 19 → j ≠ 20 → j ≠ 21 → j ≠ 22 → j ≠ 23 →
      S j = S1 j := fun j a b c d e g h => scanEff_other T S1 j a b c d e g h
  have hlk := scanEff_lookup T S1 (by rw [f]; rfl)
  have h10 : S1 10 = u := by rw [f]; rfl
  rw [h10] at hlk
  have h19 : S1 19 = [] := by rw [f]; rfl
  have h20 : S1 20 = [] := by rw [f]; rfl
  rw [h19, h20] at hlk
  have hS18 : S 18 = (match lookV T u with | some _ => [true] | none => []) := by
    have := congrArg Prod.fst hlk; rcases h : lookV T u <;> simp_all
  have hS19 : S 19 = (match lookV T u with | some v => [v.1] | none => []) := by
    have := congrArg (fun x => x.2.1) hlk; rcases h : lookV T u <;> simp_all
  have hS20 : S 20 = (match lookV T u with | some v => v.2 | none => []) := by
    have := congrArg (fun x => x.2.2) hlk; rcases h : lookV T u <;> simp_all
  have hS21 : S 21 = List.replicate T.length true := by
    rw [hS, scanEff_21, f]; rfl
  have hS22 : S 22 = CAP.drop T.length := by rw [hS, scanEff_22, f]; rfl
  have hS23 : S 23 = I.drop T.length := by rw [hS, scanEff_23, f]; rfl
  have hS1' : S 1 = C := by rw [o 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), f]; rfl
  have hS3 : S 3 = W := by rw [o 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), f]; rfl
  have hS4 : S 4 = I := by rw [o 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), f]; rfl
  have hS5 : S 5 = R := by rw [o 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), f]; rfl
  have hS40 : S 40 = es := by rw [o 40 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), f]; rfl
  have hinfo' : encodeTuple [S 1, S 3, S 18, S 19, S 20, fl (S 22 ≠ []), fl (S 23 ≠ []),
      [decide (S 21 = S 4)], S 5] = infoOf L1 C W I R CAP T := by
    rw [hS1', hS3, hS18, hS19, hS20, hS21, hS22, hS23, hS4, hS5]; rfl
  have hlu := lookV_len Be T u hT
  rw [run_pD B S (by omega) (by rw [o 24 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), f]; rfl)
    (by rw [o 25 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), f]; rfl)
    (by rw [o 26 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), f]; rfl)
    (by rw [o 41 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), f]; rfl)
    (by
      intro a ha
      simp only [infoTapes, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hS1']; omega
      · rw [hS3]; omega
      · rw [hS18]; rcases lookV T u <;> simp <;> omega
      · rw [hS19]; rcases lookV T u <;> simp <;> omega
      · rw [hS20]; exact (Nat.lt_succ_iff.mp hlu).trans hBe
      · rw [o 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), f]; simp [hS0, sB]
      · rw [o 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), f]; simp [hS0, sB]
      · rw [o 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), f]; simp [hS0, sB]
      · rw [hS5]; omega)
    (by rw [hS40]; omega) (by rw [hinfo']; exact hinfo), hinfo', hS40]

/-! ### The assembly program -/

/-- Parse `⟨⟨job, app⟩, ⟨W, I, R, CAP, TB⟩⟩`. -/
def rA (B : ℕ) : Prog 42 :=
  rdN 1 0 8 B ⨾ rdN 2 0 8 B ⨾ rdN 3 1 8 B ⨾ rdN 4 1 8 B ⨾ rdN 5 2 8 B ⨾ rdN 6 2 8 B ⨾
    rdN 7 2 8 B ⨾ rdN 9 2 8 B ⨾ rdN 10 2 8 B

/-- Move the first `m` bits of `4` to the end of `10`. -/
def appL : ℕ → Prog 42
  | 0 => Prog.nop 4
  | m + 1 => .prim (.snocHead 10 4) ⨾ .prim (.tail 4) ⨾ appL m

theorem run_appL : ∀ (m : ℕ) (s : Store 42),
    run (appL m) s = Function.update (Function.update s 10 (s 10 ++ (s 4).take m)) 4 ((s 4).drop m)
  | 0, s => by simp [appL, Function.update_eq_self]
  | m + 1, s => by
    simp only [appL, run_seq, run_prim, Prim.apply]
    rw [run_appL m]
    funext j
    simp only [Function.update_apply]
    by_cases h4 : j = 4
    · subst h4; simp [List.drop_drop, List.tail_drop, add_comm]
    · by_cases h10 : j = 10
      · subst h10
        simp only [if_true, show (10 : Fin 42) ≠ 4 by decide, if_false, List.append_assoc]
        congr 1
        cases s 4 with
        | nil => simp
        | cons a l => simp [List.take_succ_cons]
      · simp [h4, h10]

theorem lf_appL : ∀ m, (appL m).LoopFree
  | 0 => by simp [appL, Prog.nop, Prog.LoopFree]
  | m + 1 => ⟨trivial, trivial, lf_appL m⟩

theorem cf_appL : ∀ m, (appL m).CoinFree
  | 0 => rfl
  | m + 1 => by
    have := cf_appL m
    simp only [Prog.CoinFree] at this
    simp [appL, Prog.CoinFree, Prog.coinFreeB, this]

theorem pcount_appL : ∀ m, pcount (appL m) = 2 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [appL, pcount, pcount_appL m]; ring

/-- **The assembly program.** -/
def r1P (B : ℕ) : Prog 42 := rA B ⨾ appL B ⨾ frmL 11 B [5, 6, 7, 9, 10] ⨾ frmL 41 B [3, 11]

/-- The store after parsing. -/
def sR (job app W I R CAP TB : List Bool) : Store 42 := fun j =>
  if j = 3 then job else if j = 4 then app else if j = 5 then W else if j = 6 then I
  else if j = 7 then R else if j = 9 then CAP else if j = 10 then TB else []

theorem run_rA (B : ℕ) (job app W I R CAP TB : List Bool)
    (h1 : (encodeTuple [job, app]).length < B)
    (h2 : (encodeTuple [W, I, R, CAP, TB]).length < B) :
    run (rA B) (inputStore 0 (encodeTuple [encodeTuple [job, app], encodeTuple [W, I, R, CAP, TB]])) =
      sR job app W I R CAP TB := by
  have l1 := h1; rw [GGM.length_encodeTuple'] at l1; simp at l1
  have l2 := h2; rw [GGM.length_encodeTuple'] at l2; simp at l2
  simp only [rA, run_seq]
  rw [run_rdN (o := 1) (x := 0) (d := 8) (by decide) (by decide) (by decide) _
    (MultiTapeTM.frame (encodeTuple [W, I, R, CAP, TB])) B _
    (by simp [inputStore, encodeTuple_cons, encodeTuple_nil]) (by simp [inputStore]) h1]
  rw [run_rdN (o := 2) (x := 0) (d := 8) (by decide) (by decide) (by decide) _ [] B _
    (by simp) (by simp [inputStore]) h2]
  rw [run_rdN (o := 3) (x := 1) (d := 8) (by decide) (by decide) (by decide) job
    (encodeTuple [app]) B _ (by simp [inputStore, encodeTuple_cons]) (by simp [inputStore])
    (by omega)]
  rw [run_rdN (o := 4) (x := 1) (d := 8) (by decide) (by decide) (by decide) app
    [] B _ (by simp [encodeTuple_cons, encodeTuple_nil]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 5) (x := 2) (d := 8) (by decide) (by decide) (by decide) W
    (encodeTuple [I, R, CAP, TB]) B _ (by simp [inputStore, encodeTuple_cons])
    (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 6) (x := 2) (d := 8) (by decide) (by decide) (by decide) I
    (encodeTuple [R, CAP, TB]) B _ (by simp [encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 7) (x := 2) (d := 8) (by decide) (by decide) (by decide) R
    (encodeTuple [CAP, TB]) B _ (by simp [encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 9) (x := 2) (d := 8) (by decide) (by decide) (by decide) CAP
    (encodeTuple [TB]) B _ (by simp [encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o := 10) (x := 2) (d := 8) (by decide) (by decide) (by decide) TB
    [] B _ (by simp [encodeTuple_cons, encodeTuple_nil]) (by simp [inputStore]) (by omega)]
  funext j
  simp only [sR, Function.update_apply, inputStore]
  fin_cases j <;> rfl

/-- **The law of the assembly program.** -/
theorem run_r1P (B : ℕ) (job app W I R CAP TB : List Bool)
    (h1 : (encodeTuple [job, app]).length < B)
    (h2 : (encodeTuple [W, I, R, CAP, TB ++ app]).length < B) :
    run (r1P B) (inputStore 0 (encodeTuple [encodeTuple [job, app],
      encodeTuple [W, I, R, CAP, TB]])) 41 =
      encodeTuple [job, encodeTuple [W, I, R, CAP, TB ++ app]] := by
  have l1 := h1; rw [GGM.length_encodeTuple'] at l1; simp at l1
  have l2 := h2; rw [GGM.length_encodeTuple'] at l2; simp at l2
  simp only [r1P, run_seq]
  rw [run_rA B job app W I R CAP TB h1 (by
    rw [GGM.length_encodeTuple']; simp; omega), run_appL]
  set S := Function.update (Function.update (sR job app W I R CAP TB) 10
    (sR job app W I R CAP TB 10 ++ (sR job app W I R CAP TB 4).take B)) 4
    ((sR job app W I R CAP TB 4).drop B) with hS
  have f : ∀ j : Fin 42, S j = if j = 10 then TB ++ app else if j = 4 then []
      else sR job app W I R CAP TB j := by
    intro j
    simp only [hS, Function.update_apply, sR]
    have e1 : app.take B = app := List.take_of_length_le (by omega)
    have e2 : app.drop B = [] := List.drop_of_length_le (by omega)
    fin_cases j <;> simp [e1, e2]
  have hm : [5, 6, 7, 9, 10].map S = [W, I, R, CAP, TB ++ app] := by
    simp [f, sR]
  have h11 := run_frmL 11 B [5, 6, 7, 9, 10] S (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [f, sR] <;> omega)
  have e11 : S 11 = [] := by rw [f]; rfl
  rw [hm, e11, List.nil_append] at h11
  have o3 := run_frmL_other 11 B [5, 6, 7, 9, 10] S 3 (by decide) (by decide)
  have o41 := run_frmL_other 11 B [5, 6, 7, 9, 10] S 41 (by decide) (by decide)
  rw [run_frmL 41 B [3, 11] _ (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [o3, f]; simp [sR]; omega
    · rw [h11]; omega)]
  rw [o41, f]
  simp only [List.map_cons, List.map_nil]
  rw [o3, h11, f]
  simp [sR]

/-! ### Machines of loop-free programs -/

/-- The machine of a program on `42` tapes: input on `0`, output on `41`, inputs at most `n` long. -/
noncomputable def pM (P : Prog 42) (n : ℕ) : Machine :=
  Kit.machineC (.prog P) 0 41 (XProg.totalTimeT (.prog P) 0 41 n)

theorem run_pM (P : Prog 42) (hlf : P.LoopFree) (hcf : P.CoinFree) (n : ℕ) (x : List Bool)
    (hx : x.length ≤ n) : (pM P n).run x = PMF.pure (run P (inputStore 0 x) 41) := by
  rw [pM, Kit.run_machineC (.prog P) (wf_of_lf P hlf) 0 41 le_rfl x hx,
    Kit.law_eq_run_flat_of_coinFree (.prog P) hcf, PMF.pure_map]
  rfl

/-- The constant of the cost of `pM`. -/
def KM : ℕ := 9 + 6 * 3 ^ 42 * 64 * 240

theorem cost_pM_le (P : Prog 42) (hlf : P.LoopFree) (n : ℕ) :
    (pM P n).cost ≤ KM * (n + pcount P + 1) ^ 2 := by
  rw [pM, Kit.cost_machineC]
  set c := pcount P
  have hT := Kit.totalTimeT_le (p := .prog P) (n := n) (T := c * (2 * (n + c) + 5)) (M' := n + c)
    (Kit.xubp_prog (fun ℓ hℓ => ⟨Prog.timeBoundT_le_pcount P hlf ℓ hℓ,
      Prog.lenBoundT_le_pcount P hlf ℓ hℓ⟩)) 0 41
  have hs : P.size ≤ 60 * c := GGMRoutine.size_le_pcount42 P hlf
  have hsz : Nat.size (P.size + 4) ≤ P.size + 4 := GGMRoutine.size_le_self'' _
  set X := n + c + 1
  have hX : 1 ≤ X := by omega
  have h1 : XProg.totalTimeT (.prog P) 0 41 n ≤ 9 * X ^ 2 := by
    have h5 : c * (2 * (n + c) + 5) ≤ X * (5 * X) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : X * (5 * X) = 5 * X ^ 2 := by ring
    have h7 : X ≤ X ^ 2 := by nlinarith
    omega
  have h2 : 6 * (P.size + 4) * 3 ^ 42 * 3 ^ 0 * Machine.entryBits 42 (P.size + 4) 0 ≤
      6 * 3 ^ 42 * 64 * 240 * X ^ 2 := by
    unfold Machine.entryBits
    simp only [pow_zero, mul_one, mul_zero, add_zero, Nat.size_zero]
    have e1 : P.size + 4 ≤ 64 * X := by omega
    have e2 : 4 + 4 * 42 + (P.size + 4).size ≤ 240 * X := by omega
    calc 6 * (P.size + 4) * 3 ^ 42 * (4 + 4 * 42 + (P.size + 4).size)
        = 6 * 3 ^ 42 * ((P.size + 4) * (4 + 4 * 42 + (P.size + 4).size)) := by ring
      _ ≤ 6 * 3 ^ 42 * ((64 * X) * (240 * X)) := by gcongr
      _ = 6 * 3 ^ 42 * 64 * 240 * X ^ 2 := by ring
  have hsize : (XProg.prog P).size = P.size := rfl
  rw [hsize]
  unfold KM
  have e : (9 + 6 * 3 ^ 42 * 64 * 240) * X ^ 2 = 9 * X ^ 2 + 6 * 3 ^ 42 * 64 * 240 * X ^ 2 := by
    ring
  omega

/-- **The identity machine** on inputs at most `n` long. -/
noncomputable def idM (n : ℕ) : Machine := pM (.prim (.copy 41 0)) n

theorem run_idM (n : ℕ) (x : List Bool) (hx : x.length ≤ n) : (idM n).run x = PMF.pure x := by
  rw [idM, run_pM (.prim (.copy 41 0)) (by simp [Prog.LoopFree]) (cf_prim' _) n x hx]
  simp [run_prim, Prim.apply, inputStore]

theorem cost_idM_le (n : ℕ) : (idM n).cost ≤ KM * (n + 2) ^ 2 :=
  cost_pM_le _ (by simp [Prog.LoopFree]) n

end Foundations.GGMHM
