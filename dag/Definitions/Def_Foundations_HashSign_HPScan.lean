import Definitions.Def_Foundations_HashSign_HPLoops

/-!
# Hash-and-sign (Theorem 13.1): the log scan of the post-processing machine of `B_H`

The unrolled scan `scanN W n` (42 tapes) of the post-processing machine of the collision finder
`B_H`: with the encoded log `encodeTuple [encodeTuple [m₁, h₁], …]` on tape `5`, the digest `h`
on `22` and the message `m` on `3`, it finds the first entry with `hᵢ = h` and `mᵢ ≠ m`
(`List.find?`), raises the flag `6` and leaves `mᵢ` on `12` (`run_scanN`; one entry per step,
read with `rdN`, compared with `eq`; after a hit the remaining steps do nothing).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignLoops

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM

/-- One step of the scan. -/
def scanStep (W : ℕ) : Prog 42 :=
  .ifBlank 6
    (.ifBlank 5 (Prog.nop 6)
      (rdN 7 5 4 W ⨾ rdN 8 7 4 W ⨾ rdN 9 7 4 W ⨾ .prim (.eq 9 22 10) ⨾ .prim (.eq 8 3 11) ⨾
        .ifBit 10 (.ifBit 11 (Prog.nop 6) (.prim (.copy 12 8) ⨾ .prim (.snoc 6 true)))
          (Prog.nop 6) ⨾
        .prim (.clear 8) ⨾ .prim (.clear 9) ⨾ .prim (.clear 10) ⨾ .prim (.clear 11)))
    (Prog.nop 6)

/-- `n` steps of the scan. -/
def scanN (W : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 6
  | n + 1 => scanStep W ⨾ scanN W n

/-- The encoded log. -/
def encL (l : List (List Bool × List Bool)) : List Bool :=
  encodeTuple (l.map fun e => encodeTuple [e.1, e.2])

theorem run_scanN_done (W : ℕ) : ∀ (n : ℕ) (s : Store 42), s 6 ≠ [] → run (scanN W n) s = s
  | 0, s, _ => by simp [scanN]
  | n + 1, s, h => by
    rw [scanN, run_seq, scanStep, run_ifBlank, if_neg h, run_nop, run_scanN_done W n s h]

theorem run_scanStep (W : ℕ) (s : Store 42) (e : List Bool × List Bool)
    (l : List (List Bool × List Bool)) (h5 : s 5 = encL (e :: l)) (h6 : s 6 = [])
    (h4 : s 4 = []) (h7 : s 7 = []) (h8 : s 8 = []) (h9 : s 9 = []) (h10 : s 10 = [])
    (h11 : s 11 = []) (h12 : s 12 = []) (he : (encodeTuple [e.1, e.2]).length < W) :
    run (scanStep W) s =
      if e.2 = s 22 ∧ e.1 ≠ s 3 then
        Function.update (Function.update (Function.update s 5 (encL l)) 12 e.1) 6 [true]
      else Function.update s 5 (encL l) := by
  have hl := he
  rw [ElG.len_tuple2] at hl
  rw [encL, List.map_cons, encodeTuple_cons] at h5
  rw [scanStep, run_ifBlank, if_pos h6, run_ifBlank, if_neg (by rw [h5]; simp [NumberKit.frame_eq])]
  simp only [run_seq]
  rw [run_rdN (o := 7) (x := 5) (d := 4) (by decide) (by decide) (by decide) _ _ W s h5 h4 he]
  rw [run_rdN (o := 8) (x := 7) (d := 4) (by decide) (by decide) (by decide) e.1
    (MultiTapeTM.frame e.2) W _ (by simp [h7, encodeTuple_cons, encodeTuple_nil])
    (by simp [h4]) (by omega)]
  rw [run_rdN (o := 9) (x := 7) (d := 4) (by decide) (by decide) (by decide) e.2
    [] W _ (by simp) (by simp [h4]) (by omega)]
  simp only [run_prim, Prim.apply, run_ifBit, run_seq, run_nop]
  by_cases hq : e.2 = s 22 ∧ e.1 ≠ s 3
  · rw [if_pos hq]
    funext j
    simp [Function.update_apply, h8, h9, hq.1, hq.2, hd]
    fin_cases j <;> simp [h6, h7, h8, h9, h10, h11, h12, encL]
  · rw [if_neg hq]
    funext j
    by_cases h2 : e.2 = s 22
    · have h1 : e.1 = s 3 := by tauto
      simp [Function.update_apply, h8, h9, h1, h2, hd]
      fin_cases j <;> simp [h6, h7, h8, h9, h10, h11, h12, encL]
    · simp [Function.update_apply, h8, h9, h2, hd]
      fin_cases j <;> simp [h6, h7, h8, h9, h10, h11, h12, encL]

/-- **The scan.** -/
theorem run_scanN (W : ℕ) :
    ∀ (n : ℕ) (l : List (List Bool × List Bool)) (s : Store 42), s 5 = encL l → s 6 = [] →
      s 4 = [] → s 7 = [] → s 8 = [] → s 9 = [] → s 10 = [] → s 11 = [] → s 12 = [] →
      l.length ≤ n → (∀ e ∈ l, (encodeTuple [e.1, e.2]).length < W) →
      run (scanN W n) s 6 =
          (if (l.find? fun e => decide (e.2 = s 22 ∧ e.1 ≠ s 3)).isSome then [true] else []) ∧
        run (scanN W n) s 12 =
          ((l.find? fun e => decide (e.2 = s 22 ∧ e.1 ≠ s 3)).map Prod.fst).getD [] ∧
        run (scanN W n) s 1 = s 1 ∧ run (scanN W n) s 3 = s 3
  | n, [], s, h5, h6, _, _, _, _, _, _, h12, _, _ => by
    have h5' : s 5 = [] := by rw [h5]; rfl
    have hr : run (scanN W n) s = s := by
      cases n with
      | zero => simp [scanN]
      | succ n =>
        rw [scanN, run_seq, scanStep, run_ifBlank, if_pos h6, run_ifBlank, if_pos h5', run_nop]
        cases n with
        | zero => simp [scanN]
        | succ n =>
          -- an empty log: every remaining step does nothing
          have : ∀ m, run (scanN W m) s = s := by
            intro m
            induction m with
            | zero => simp [scanN]
            | succ m ih =>
              rw [scanN, run_seq, scanStep, run_ifBlank, if_pos h6, run_ifBlank, if_pos h5',
                run_nop, ih]
          exact this _
    simp [hr, h6, h12]
  | 0, e :: l, s, _, _, _, _, _, _, _, _, _, hn, _ => by simp at hn
  | n + 1, e :: l, s, h5, h6, h4, h7, h8, h9, h10, h11, h12, hn, hw => by
    rw [scanN, run_seq, run_scanStep W s e l h5 h6 h4 h7 h8 h9 h10 h11 h12 (hw e (by simp))]
    by_cases hq : e.2 = s 22 ∧ e.1 ≠ s 3
    · rw [if_pos hq, run_scanN_done W n _ (by simp)]
      simp [List.find?_cons, hq]
    · rw [if_neg hq]
      have ih := run_scanN W n l (Function.update s 5 (encL l)) (by simp) (by simp [h6])
        (by simp [h4]) (by simp [h7]) (by simp [h8]) (by simp [h9]) (by simp [h10]) (by simp [h11])
        (by simp [h12]) (by simp at hn; omega) (fun e' he' => hw e' (by simp [he']))
      simp only [Function.update_apply, show (22 : Fin 42) ≠ 5 by decide,
        show (3 : Fin 42) ≠ 5 by decide, show (1 : Fin 42) ≠ 5 by decide, if_false] at ih
      rw [List.find?_cons, show (decide (e.2 = s 22 ∧ e.1 ≠ s 3)) = false by simp [hq]]
      exact ih

theorem lf_scanN (W : ℕ) : ∀ n, (scanN W n).LoopFree
  | 0 => trivial
  | n + 1 => by
    have := lf_scanN W n
    have := fun (o x d : Fin 42) => lf_rdN o x d W
    simp_all [scanN, scanStep, Prog.LoopFree, Prog.nop]

theorem cf_scanN (W : ℕ) : ∀ n, (scanN W n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_scanN W n
    have := fun (o x d : Fin 42) => cf_rdN' o x d W
    simp_all [scanN, scanStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem pcount_scanN (W : ℕ) : ∀ n, pcount (scanN W n) = n * (24 * W + 22) + 1
  | 0 => by simp [scanN, Prog.nop, pcount]
  | n + 1 => by
    simp only [scanN, scanStep, pcount, pcount_rdN, pcount_scanN W n, Prog.nop]; ring

end Foundations.HashSignLoops
