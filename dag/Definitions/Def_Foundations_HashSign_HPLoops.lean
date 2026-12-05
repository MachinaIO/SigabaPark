import Definitions.Def_Foundations_HashSign_HLoops

/-!
# Hash-and-sign (Theorem 13.1): loop-free programs of the post-processing machine of `B_H`

Unrolled (loop-free) tape programs used by the post-processing machine of the collision finder
`B_H` (`Def_Foundations_HashSign_HKits`), with their laws on the pure semantics `Prog.run`:

* `revN o x n`: `o := reverse x ++ o`, `x := []` (`run_revN`);
* `ddN u a b e d x n`: on `x = dbl v ++ true :: false :: r` (bits doubled, then the separator
  `[true, false]`), `u := reverse v ++ u`, `x := r`, and the done flag `d` is raised (`run_ddN`):
  with `x` the reversal of `pairOut o w = o ++ false :: true :: dbl w`, this recovers `w`, and `x`
  is left with the reversal of `o`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignLoops

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM SigabaNeo.Inline

variable {k : ℕ}

/-! ### Reversal -/

/-- One step of `revN`. -/
def revStep (o x : Fin k) : Prog k :=
  .ifBlank x (Prog.nop o) (.seq (.prim (.consHead o x)) (.prim (.tail x)))

/-- `o := reverse x ++ o`, `x := []`, in `n` unrolled steps. -/
def revN (o x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (revStep o x) (revN o x n)

theorem run_revN {o x : Fin k} (hox : o ≠ x) : ∀ (n : ℕ) (s : Store k), (s x).length ≤ n →
    run (revN o x n) s = Function.update (Function.update s o ((s x).reverse ++ s o)) x []
  | 0, s, h => by
    have h0 : s x = [] := List.length_eq_zero_iff.mp (by omega)
    funext i
    by_cases hi : i = x
    · subst hi; simp [revN, h0]
    · simp [revN, h0, hi]
  | n + 1, s, h => by
    rw [revN, run_seq, revStep, run_ifBlank]
    cases hs : s x with
    | nil =>
      rw [if_pos rfl, run_nop, run_revN hox n s (by rw [hs]; simp), hs]
    | cons b r =>
      rw [if_neg (by simp), run_seq, run_prim, run_prim]
      rw [hs] at h
      rw [run_revN hox n _ (by simp [Prim.apply, hox.symm, hs] at h ⊢; omega)]
      funext i
      by_cases hi : i = x
      · subst hi; simp [Prim.apply]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hox, hox.symm, hs, hi]
        · simp [Prim.apply, hi, ho]

theorem lf_revN (o x : Fin k) : ∀ n, (revN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨⟨trivial, trivial, trivial⟩, lf_revN o x n⟩

theorem cf_revN (o x : Fin k) : ∀ n, (revN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_revN o x n
    simp_all [revN, revStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem pcount_revN (o x : Fin k) : ∀ n, pcount (revN o x n) = 4 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [revN, revStep, pcount, pcount_revN o x n, Prog.nop]; omega

/-! ### Undoubling -/

/-- One step of `ddN`: unless `d` is raised, take two bits of `x`; if they are equal, put the bit
in front of `u`, otherwise raise `d`. -/
def ddStep (u a b e d x : Fin k) : Prog k :=
  .ifBlank d
    (.seq (.prim (.pop x a)) <| .seq (.prim (.pop x b)) <| .seq (.prim (.eq a b e)) <|
      .seq (.ifBit e (.prim (.consHead u a)) (.prim (.snoc d true))) <|
        .seq (.prim (.clear a)) <| .seq (.prim (.clear b)) (.prim (.clear e)))
    (Prog.nop u)

/-- `n` steps of `ddStep`. -/
def ddN (u a b e d x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop u
  | n + 1 => .seq (ddStep u a b e d x) (ddN u a b e d x n)

theorem run_ddN_done (u a b e d x : Fin k) : ∀ (n : ℕ) (s : Store k), s d ≠ [] →
    run (ddN u a b e d x n) s = s
  | 0, s, _ => by simp [ddN]
  | n + 1, s, h => by
    rw [ddN, run_seq, ddStep, run_ifBlank, if_neg h, run_nop, run_ddN_done u a b e d x n s h]

/-- The tapes of `ddN` are distinct. -/
structure Dist6 (u a b e d x : Fin k) : Prop where
  ua : u ≠ a
  ub : u ≠ b
  ue : u ≠ e
  ud : u ≠ d
  ux : u ≠ x
  ab : a ≠ b
  ae : a ≠ e
  ad : a ≠ d
  ax : a ≠ x
  be : b ≠ e
  bd : b ≠ d
  bx : b ≠ x
  ed : e ≠ d
  ex : e ≠ x
  dx : d ≠ x

theorem run_ddN {u a b e d x : Fin k} (hD : Dist6 u a b e d x) :
    ∀ (v r : List Bool) (n : ℕ) (s : Store k), s x = dbl v ++ true :: false :: r →
      s a = [] → s b = [] → s e = [] → s d = [] → v.length < n →
      run (ddN u a b e d x n) s =
        Function.update (Function.update (Function.update s u (v.reverse ++ s u)) x r) d [true]
  | [], r, n + 1, s, hx, ha, hb, he, hd, _ => by
    obtain ⟨ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx⟩ := hD
    rw [ddN, run_seq, ddStep, run_ifBlank, if_pos hd]
    simp only [run_seq, run_prim, Prim.apply, run_ifBit]
    rw [run_ddN_done u a b e d x n _ (by
      simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, Function.update_apply, hx, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm, ae.symm,
        ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hd])]
    funext i
    simp only [Function.update_apply]
    by_cases h1 : i = d
    · subst h1
      simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm, ae.symm, ad.symm, ax.symm,
        be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hd, ud.symm]
    · by_cases h2 : i = x
      · subst h2
        simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm, ae.symm, ad.symm, ax.symm,
          be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hd, ux.symm, h1]
      · by_cases h3 : i = u
        · subst h3
          simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm, ae.symm, ad.symm, ax.symm,
            be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hd, ua, ub, ue, ud, ux]
        · by_cases h4 : i = a
          · subst h4; simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, ha, ab, ae, h1, h2, h3, hd, ad, ax]
          · by_cases h5 : i = b
            · subst h5; simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, hb, be, h1, h2, h3, h4, hd, bd, bx]
            · by_cases h6 : i = e
              · subst h6; simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, he, h1, h2, h3, h4, h5, hd, ed, ex]
              · simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx, h1, h2, h3, h4, h5, h6, hd]
  | c :: v, r, n + 1, s, hx, ha, hb, he, hd, hn => by
    have hD' := hD
    obtain ⟨ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx⟩ := hD
    rw [ddN, run_seq, ddStep, run_ifBlank, if_pos hd]
    simp only [run_seq, run_prim, Prim.apply, run_ifBit]
    have hx' : s x = c :: c :: (dbl v ++ true :: false :: r) := by rw [hx]; simp
    rw [run_ddN hD' v r n _ (by
        simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, Function.update_apply, hx', ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm,
          ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, ux.symm])
      (by simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, Function.update_apply]) (by simp [Function.update_apply, ab.symm])
      (by simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, Function.update_apply, ae.symm, be.symm])
      (by simp [ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, Function.update_apply, hx', hd, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm,
          ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hd, hd])
      (by simp at hn; omega)]
    funext i
    simp only [Function.update_apply]
    by_cases h1 : i = d
    · subst h1; simp
    · by_cases h2 : i = x
      · subst h2; simp [hx', ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, h1]
      · by_cases h3 : i = u
        · subst h3
          simp [hx', ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hx', ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ab.symm, ae.symm, ad.symm, ax.symm,
            be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hd, ua, ub, ue, ud, ux, hd]
        · by_cases h4 : i = a
          · subst h4; simp [hx', ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, ha, h1, h2, h3]
          · by_cases h5 : i = b
            · subst h5; simp [hx', ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, hb, h1, h2, h3, h4]
            · by_cases h6 : i = e
              · subst h6; simp [hx', ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, he, h1, h2, h3, h4, h5]
              · simp [hx', ua, ub, ue, ud, ux, ab, ae, ad, ax, be, bd, bx, ed, ex, dx, ua.symm, ub.symm, ue.symm, ud.symm, ux.symm, ab.symm, ae.symm, ad.symm, ax.symm, be.symm, bd.symm, bx.symm, ed.symm, ex.symm, dx.symm, h1, h2, h3, h4, h5, h6]

theorem lf_ddN (u a b e d x : Fin k) : ∀ n, (ddN u a b e d x n).LoopFree
  | 0 => trivial
  | n + 1 => by
    have := lf_ddN u a b e d x n
    simp_all [ddN, ddStep, Prog.LoopFree, Prog.nop]

theorem cf_ddN (u a b e d x : Fin k) : ∀ n, (ddN u a b e d x n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_ddN u a b e d x n
    simp_all [ddN, ddStep, Prog.CoinFree, Prog.coinFreeB, Prog.nop]

theorem pcount_ddN (u a b e d x : Fin k) : ∀ n, pcount (ddN u a b e d x n) = 11 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [ddN, ddStep, pcount, pcount_ddN u a b e d x n, Prog.nop]; omega

end Foundations.HashSignLoops
