import Definitions.Def_Foundations_RSATDF_MachCommon
import Definitions.Def_Foundations_Schnorr_Machines

/-!
# The modular-exponentiation core of the RSA machines `F` and `I`

Shared pieces of the explicit machines for `F(pk, x) = x^e mod n` and `I(sk, y) = y^d mod n`
(Boneh–Shoup v0.6, Section 10.3), on the 42-tape machine shape `SchnorrM.machB` of
`Def_Foundations_Schnorr_Machines` (bounded loader, coins, loop-free setup, `NoGrow` core,
loop-free output).

Registers (width `W = 2ℓ + 1`, so `2n ≤ 2^W` for `n < 2^{2ℓ}`): `3` the modulus `n`, `4` the
constant `c = 1 mod n` (`setC`: `0` when `n = 1`, else `1`), `5` the exponent (any length), `6`
the base (any length), `7` the word of `1`, `8` a flag, `10` the result, `11` the reduced base.

* `core`: `11 := (c · [6]) mod n` (`mulModP`, which accepts a multiplier word of any length),
  `10 := (c · [11]^{[5]}) mod n` (`powModP`); `run_core`: tape `10` is
  `toBits W ([6]^{[5]} mod n)`, tape `1` is unchanged.
* `post`: frame the low `2ℓ` bits of tape `10` onto the output.
* `pairsN`: read the first bits of a frame without its end marker (the secret key frame holds
  `n` followed by `d`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.RSATDF.FSI

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM

/-! ### Arithmetic -/

theorem key_mod (n Y d : ℕ) (hn : 1 ≤ n) : 1 % n * (1 % n * Y % n) ^ d % n = Y ^ d % n := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h; simp [Nat.mod_one]
  · rw [Nat.mod_eq_of_lt h, one_mul, one_mul, ← Nat.pow_mod]

/-! ### The core -/

/-- `mulModP` on `0 ↦ 11`, `1 ↦ 4`, `2 ↦ 6`, `3 ↦ 3`, scratch `19 … 34`. -/
def uM : Fin 20 → Fin 42 :=
  ![11, 4, 6, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
/-- `powModP` on `0 ↦ 10`, `1 ↦ 11`, `2 ↦ 5`, `3 ↦ 3`, `4 ↦ 4`, scratch `19 … 41`. -/
def uP : Fin 28 → Fin 42 :=
  ![10, 11, 5, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
    38, 39, 40, 41]

theorem uM_inj : Function.Injective uM := by decide
theorem uP_inj : Function.Injective uP := by decide
theorem uM_sc : ∀ i : Fin 20, 4 ≤ i.val → 19 ≤ (uM i).val := by decide
theorem uP_sc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (uP i).val := by decide

/-- The core: `11 := c · [6] mod n`, `10 := c · [11]^{[5]} mod n`. -/
def core : Prog 42 := map uM ModArith.mulModP ⨾ map uP ModArith.powModP

theorem ng_core : core.NoGrow := rfl
theorem wf_core : core.WF := wf_of_wfB (by decide)
theorem tbC_core : tbC core = 2327 := rfl
theorem tbD_core : tbD core = 4 := rfl
theorem size_core : core.size ≤ 62000 := by
  simp only [core, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
    (ModArith.bounds_powModP 0).2.2]; norm_num

/-- **The core**: tape `10` gets `toBits W ([6]^{[5]} mod n)`; tape `1` is unchanged. -/
theorem run_core (s : Store 42) (hB : Blank19 s) (n W : ℕ) (hn : 1 ≤ n) (hnW : 2 * n ≤ 2 ^ W)
    (h3l : (s 3).length = W) (h3v : val (s 3) = n) (h4l : (s 4).length = W)
    (h4v : val (s 4) = 1 % n) :
    run core s 10 = toBits W (val (s 6) ^ val (s 5) % n) ∧ run core s 1 = s 1 := by
  have hW : s 3 ≠ [] := by
    intro h; rw [h] at h3v; simp at h3v; omega
  have h1 : run (map uM ModArith.mulModP) s =
      Function.update s 11 (ModArith.mulModW (s 3) (s 4) (s 6)) :=
    ModArith.run_map_mulModP uM_inj s (fun i hi => hB _ (uM_sc i hi)) (by
      show (s 4).length = (s 3).length; rw [h3l, h4l]) hW (by
      show val (s 4) < val (s 3); rw [h4v, h3v]; exact Nat.mod_lt _ (by omega))
      (by show 2 * val (s 3) ≤ 2 ^ (s 3).length; rw [h3v, h3l]; exact hnW)
  set s1 := Function.update s 11 (ModArith.mulModW (s 3) (s 4) (s 6)) with hs1
  have e3 : s1 3 = s 3 := by simp [hs1]
  have e4 : s1 4 = s 4 := by simp [hs1]
  have e5 : s1 5 = s 5 := by simp [hs1]
  have e11 : s1 11 = ModArith.mulModW (s 3) (s 4) (s 6) := by simp [hs1]
  have v11 : val (s1 11) = 1 % n * val (s 6) % n := by
    rw [e11, ModArith.val_mulModW _ _ (by rw [h3v]; omega), h4v, h3v]
  have h2 : run (map uP ModArith.powModP) s1 =
      Function.update s1 10 (ModArith.powModW (s1 3) (s1 4) (s1 11) (s1 5)) :=
    ModArith.run_map_powModP uP_inj s1 (fun i hi => by
        have := uP_sc i hi
        rw [hs1, Function.update_of_ne (by intro h; rw [h] at this; simp at this)]
        exact hB _ this)
      (by show (s1 11).length = (s1 3).length
          rw [e11, e3, ModArith.length_mulModW])
      (by show (s1 4).length = (s1 3).length; rw [e3, e4, h3l, h4l])
      (by show s1 3 ≠ []; rw [e3]; exact hW)
      (by show val (s1 11) < val (s1 3); rw [v11, e3, h3v]; exact Nat.mod_lt _ (by omega))
      (by show val (s1 4) < val (s1 3); rw [e3, e4, h4v, h3v]; exact Nat.mod_lt _ (by omega))
      (by show 2 * val (s1 3) ≤ 2 ^ (s1 3).length; rw [e3, h3v, h3l]; exact hnW)
  refine ⟨?_, ?_⟩
  · rw [core, run_seq, h1, h2, Function.update_self, ModArith.powModW, e3, e4, e5, v11, h3v, h3l,
      h4v, key_mod n _ _ hn]
  · rw [core, run_seq, h1, h2]; simp [hs1]

/-! ### The output -/

/-- Frame the low `2ℓ` bits of tape `10` onto the output. -/
def post (L : ℕ) : Prog 42 := outG 1 10 L

theorem run_post_out (L W z : ℕ) (hLW : L ≤ W) (s : Store 42) (h1 : s 1 = [])
    (h10 : s 10 = toBits W z) :
    run (post L) s 1 = encodeTuple [toBits L z] := by
  rw [post, run_outG (by decide) _ _ (by rw [h10, length_toBits]; exact hLW)]
  simp [h1, h10, ModArith.take_toBits _ _ _ hLW, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem lf_post (L : ℕ) : (post L).LoopFree := lf_outG _ _ _
theorem cf_post (L : ℕ) : (post L).CoinFree := cf_outG _ _ _
theorem wf_post (L : ℕ) : (post L).WF := wf_outG _ _ _
theorem pcount_post (L : ℕ) : pcount (post L) = 3 * L + 3 := pcount_outG _ _ _

/-! ### Reading the first bits of a frame -/

variable {k : ℕ}

/-- Read `m` payload bits of a frame from `x` onto the end of `o`, keeping the rest of the frame
(no end marker is consumed). -/
def pairsN (o x : Fin k) : ℕ → Prog k
  | 0 => .prim (.copy x x)
  | m + 1 => .seq (.prim (.tail x)) (.seq (.prim (.snocHead o x)) (.seq (.prim (.tail x))
      (pairsN o x m)))

theorem run_pairsN {o x : Fin k} (hox : o ≠ x) : ∀ (u r : List Bool) (s : Store k),
    s x = NumberKit.frameBody u ++ r →
    Prog.run (pairsN o x u.length) s = Function.update (Function.update s o (s o ++ u)) x r
  | [], r, s, h => by
    simp only [List.length_nil, pairsN, run_prim, Prim.apply]
    simp only [NumberKit.frameBody, List.flatMap_nil, List.nil_append] at h
    funext i
    by_cases hi : i = x
    · subst hi; simp [h]
    · by_cases ho : i = o
      · subst ho; simp [hi]
      · simp [hi, ho]
  | b :: u, r, s, h => by
    simp only [List.length_cons, pairsN, run_seq, run_tail, run_prim, Prim.apply]
    rw [run_pairsN hox u r _ (by simp [hox.symm, h, NumberKit.frameBody])]
    funext i
    by_cases hi : i = x
    · subst hi; simp
    · by_cases ho : i = o
      · subst ho; simp [hox, h, NumberKit.frameBody]
      · simp [hi, ho]

theorem lf_pairsN (o x : Fin k) : ∀ n, (pairsN o x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, lf_pairsN o x n⟩

theorem pcount_pairsN (o x : Fin k) : ∀ n, pcount (pairsN o x n) = 3 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [pairsN, pcount, pcount_pairsN o x n]; ring

theorem cf_pairsN (o x : Fin k) : ∀ n, (pairsN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by simpa [Prog.CoinFree, pairsN, Prog.coinFreeB] using cf_pairsN o x n

theorem wf_pairsN (o x : Fin k) : ∀ n, (pairsN o x n).WF
  | 0 => trivial
  | n + 1 => ⟨trivial, trivial, trivial, wf_pairsN o x n⟩

theorem frame_append_eq (a b : List Bool) :
    MultiTapeTM.frame (a ++ b) = NumberKit.frameBody a ++ MultiTapeTM.frame b := by
  simp [NumberKit.frame_eq, NumberKit.frameBody, List.flatMap_append]

end Foundations.RSATDF.FSI
