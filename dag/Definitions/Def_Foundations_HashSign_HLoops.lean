import Definitions.Def_Foundations_HashSign_HPre

/-!
# Hash-and-sign (Theorem 13.1): loop-free word programs for the closed machines of `B_H`

Unrolled (loop-free) tape programs used by the handler and post-processing machines of the
collision finder `B_H` (`Def_Foundations_HashSign_HKits`), with their laws on the pure semantics
`Prog.run`:

* `unyN o x n`: `o := o ++ 1^{|x|}`, `x := []` (for `|x| ≤ n`; `run_unyN`);
* `lenTest y z g m ls`: `m := [true]` if `y = 1^ℓ` for some `ℓ ∈ ls`, else unchanged
  (`run_lenTest`); with `y = 1^{|C|}` this decides `|C| ∈ ls` (the message test of `H`);
* `cntN c e x d B n`: count the frames of `x = encodeTuple ws` (each of fewer than `B` data bits,
  at most `n` of them) in unary onto `c`, consuming `x` (`run_cntN`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignLoops

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM

variable {k : ℕ}

/-! ### Unary length -/

theorem rep_snoc (n : ℕ) : List.replicate n true ++ [true] = true :: List.replicate n true := by
  rw [← List.replicate_succ', List.replicate_succ]

/-- One step of `unyN`. -/
def unyStep (o x : Fin k) : Prog k :=
  .ifBlank x (Prog.nop o) (.seq (.prim (.snoc o true)) (.prim (.tail x)))

/-- `o := o ++ 1^{|x|}`, `x := []`, in `n` unrolled steps. -/
def unyN (o x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (unyStep o x) (unyN o x n)

theorem run_unyN {o x : Fin k} (hox : o ≠ x) : ∀ (n : ℕ) (s : Store k), (s x).length ≤ n →
    run (unyN o x n) s =
      Function.update (Function.update s o (s o ++ List.replicate (s x).length true)) x []
  | 0, s, h => by
    have h0 : s x = [] := List.length_eq_zero_iff.mp (by omega)
    funext i
    by_cases hi : i = x
    · subst hi; simp [unyN, h0]
    · simp [unyN, h0, hi]
  | n + 1, s, h => by
    rw [unyN, run_seq, unyStep, run_ifBlank]
    cases hs : s x with
    | nil =>
      rw [if_pos rfl, run_nop, run_unyN hox n s (by rw [hs]; simp), hs]
    | cons b r =>
      rw [if_neg (by simp), run_seq, run_prim, run_prim]
      rw [hs] at h
      rw [run_unyN hox n _ (by simp [Prim.apply, hox.symm, hs] at h ⊢; omega)]
      funext i
      by_cases hi : i = x
      · subst hi; simp [Prim.apply]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hox, hox.symm, hs, hi, rep_snoc]; rfl
        · simp [Prim.apply, hi, ho]

theorem lf_unyN (o x : Fin k) : ∀ n, (unyN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨⟨trivial, trivial, trivial⟩, lf_unyN o x n⟩


theorem cf_unyN (o x : Fin k) : ∀ n, (unyN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_unyN o x n
    simp_all [unyN, unyStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem pcount_unyN (o x : Fin k) : ∀ n, pcount (unyN o x n) = 4 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [unyN, unyStep, pcount, pcount_unyN o x n, Prog.nop]; omega

/-! ### Membership of a unary length in a list -/

/-- `m := [true]` if `y = 1^ℓ` for some `ℓ ∈ ls` (scratch `z`, `g`). -/
def lenTest (y z g m : Fin k) : List ℕ → Prog k
  | [] => Prog.nop m
  | l :: ls => .seq (NumberKit.emitW z (List.replicate l true)) <| .seq (.prim (.eq y z g)) <|
      .seq (.ifBit g (.seq (.prim (.clear m)) (.prim (.snoc m true))) (Prog.nop m)) <|
        .seq (.prim (.clear z)) <| .seq (.prim (.clear g)) (lenTest y z g m ls)

theorem run_lenTest {y z g m : Fin k} (hyz : y ≠ z) (hyg : y ≠ g) (hym : y ≠ m) (hzg : z ≠ g)
    (hzm : z ≠ m) (hgm : g ≠ m) :
    ∀ (ls : List ℕ) (s : Store k), s z = [] → s g = [] →
      run (lenTest y z g m ls) s =
        Function.update s m (if ∃ l ∈ ls, s y = List.replicate l true then [true] else s m)
  | [], s, _, _ => by simp [lenTest]
  | l :: ls, s, hz, hg => by
    rw [lenTest]
    simp only [run_seq, NumberKit.run_emitW, run_prim, run_ifBit, Prim.apply, hz, List.nil_append]
    by_cases hl : s y = List.replicate l true
    · have hc : hd (Function.update (Function.update s z (List.replicate l true)) g
          [decide (Function.update s z (List.replicate l true) y =
            Function.update s z (List.replicate l true) z)] g) = true := by
        simp [hd, Function.update_apply, hyz, hl]
      rw [if_pos hc]

      rw [run_lenTest hyz hyg hym hzg hzm hgm ls _ (by simp [Function.update_apply, hzm.symm])
        (by simp [Function.update_apply])]
      funext i
      by_cases hi : i = m
      · subst hi; simp [Function.update_apply, hl, hym, hzm, hgm, hzm.symm, hgm.symm, hyz, hyg]
      · by_cases hi2 : i = g
        · subst hi2; simp [Function.update_apply, hi, hg]
        · by_cases hi3 : i = z
          · subst hi3; simp [Function.update_apply, hi, hz, hzg]
          · simp [Function.update_apply, hi, hi2, hi3]
    · have hc : ¬ hd (Function.update (Function.update s z (List.replicate l true)) g
          [decide (Function.update s z (List.replicate l true) y =
            Function.update s z (List.replicate l true) z)] g) = true := by
        simp [hd, Function.update_apply, hyz, hl]
      rw [if_neg hc]
      try simp only [run_seq, run_prim, Prim.apply, run_nop]
      rw [run_lenTest hyz hyg hym hzg hzm hgm ls _ (by simp [Function.update_apply])
        (by simp [Function.update_apply])]
      funext i
      by_cases hi : i = m
      · subst hi; simp [Function.update_apply, hl, hym, hzm, hgm, hzm.symm, hgm.symm, hyz, hyg]
      · by_cases hi2 : i = g
        · subst hi2; simp [Function.update_apply, hi, hg]
        · by_cases hi3 : i = z
          · subst hi3; simp [Function.update_apply, hi, hz, hzg]
          · simp [Function.update_apply, hi, hi2, hi3]

theorem lf_lenTest (y z g m : Fin k) : ∀ ls, (lenTest y z g m ls).LoopFree
  | [] => trivial
  | l :: ls => ⟨DHM.lf_emitW _ _, trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial, trivial,
      lf_lenTest y z g m ls⟩

theorem cf_emitW' (o : Fin k) : ∀ C : List Bool, (NumberKit.emitW o C).CoinFree
  | [] => rfl
  | b :: bs => by
    have := cf_emitW' o bs
    simp_all [NumberKit.emitW, Prog.CoinFree, Prog.coinFreeB]

theorem cf_lenTest (y z g m : Fin k) : ∀ ls, (lenTest y z g m ls).CoinFree
  | [] => rfl
  | l :: ls => by
    have h1 := cf_lenTest y z g m ls
    have h2 := cf_emitW' z (List.replicate l true)
    simp_all [lenTest, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem pcount_lenTest (y z g m : Fin k) : ∀ ls,
    pcount (lenTest y z g m ls) = (ls.map fun l => l + 8).sum + 1
  | [] => rfl
  | l :: ls => by
    simp only [lenTest, pcount, DHM.pcount_emitW, List.length_replicate, pcount_lenTest y z g m ls,
      Prog.nop, List.map_cons, List.sum_cons]
    omega

/-! ### Counting frames -/

/-- One step of `cntN`. -/
def cntStep (c e x d : Fin k) (B : ℕ) : Prog k :=
  .ifBlank x (Prog.nop c) (.seq (rdN e x d B) (.seq (.prim (.clear e)) (.prim (.snoc c true))))

/-- Count the frames of `x` in unary onto `c`, in `n` unrolled steps. -/
def cntN (c e x d : Fin k) (B : ℕ) : ℕ → Prog k
  | 0 => Prog.nop c
  | n + 1 => .seq (cntStep c e x d B) (cntN c e x d B n)

theorem run_cntN {c e x d : Fin k} (hce : c ≠ e) (hcx : c ≠ x) (hcd : c ≠ d) (hex : e ≠ x)
    (hed : e ≠ d) (hxd : x ≠ d) (B : ℕ) :
    ∀ (n : ℕ) (ws : List (List Bool)) (s : Store k), s x = encodeTuple ws → ws.length ≤ n →
      (∀ w ∈ ws, w.length < B) → s e = [] → s d = [] →
      run (cntN c e x d B n) s =
        Function.update (Function.update s c (s c ++ List.replicate ws.length true)) x []
  | 0, ws, s, hx, hl, _, _, _ => by
    have h0 : ws = [] := List.length_eq_zero_iff.mp (by omega)
    subst h0
    funext i
    by_cases hi : i = x
    · subst hi; simp [cntN, hx, Prog.encodeTuple_nil]
    · simp [cntN, hi]
  | n + 1, [], s, hx, _, _, _, _ => by
    rw [cntN, run_seq, cntStep, run_ifBlank, if_pos (by rw [hx, Prog.encodeTuple_nil]), run_nop,
      run_cntN hce hcx hcd hex hed hxd B n [] s hx (by simp) (by simp) ‹_› ‹_›]
  | n + 1, w :: ws, s, hx, hl, hw, he, hd' => by
    rw [Prog.encodeTuple_cons] at hx
    rw [cntN, run_seq, cntStep, run_ifBlank, if_neg (by rw [hx]; simp [NumberKit.frame_eq]),
      run_seq, run_rdN hex hed hxd w (encodeTuple ws) B s hx hd' (hw w (by simp)), run_seq,
      run_prim, run_prim]
    rw [run_cntN hce hcx hcd hex hed hxd B n ws _ (by simp [Prim.apply, hcx.symm, hex.symm])
      (by simp at hl; omega) (fun v hv => hw v (by simp [hv]))
      (by simp [Prim.apply, hce.symm]) (by simp [Prim.apply, hcd.symm, hed.symm, hxd.symm, hd'])]
    funext i
    by_cases hi : i = x
    · subst hi; simp [Prim.apply]
    · by_cases hi2 : i = c
      · subst hi2; simp [Prim.apply, hce, hcx]; rfl
      · by_cases hi3 : i = e
        · subst hi3; simp [Prim.apply, hi, hi2, he]
        · simp [Prim.apply, hi, hi2, hi3]

theorem lf_cntN (c e x d : Fin k) (B : ℕ) : ∀ n, (cntN c e x d B n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨⟨trivial, lf_rdN _ _ _ _, trivial, trivial⟩, lf_cntN c e x d B n⟩

theorem cf_rdN' (o x d : Fin k) (B : ℕ) : (rdN o x d B).CoinFree := by
  have h : ∀ n, (rdLoop o x d n).CoinFree := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp_all [rdLoop, rdStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop]
  have := h B
  simp_all [rdN, Prog.CoinFree, Prog.coinFreeB]

theorem cf_cntN (c e x d : Fin k) (B : ℕ) : ∀ n, (cntN c e x d B n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have h1 := cf_cntN c e x d B n
    have h2 := cf_rdN' e x d B
    simp_all [cntN, cntStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem pcount_cntN (c e x d : Fin k) (B : ℕ) : ∀ n,
    pcount (cntN c e x d B n) = n * (8 * B + 6) + 1
  | 0 => by simp [cntN, Prog.nop, pcount]
  | n + 1 => by
    simp only [cntN, cntStep, pcount, pcount_rdN, pcount_cntN c e x d B n, Prog.nop]; ring

end Foundations.HashSignLoops
