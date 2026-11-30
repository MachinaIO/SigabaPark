import Definitions.Def_Foundations_HashSign_SProgs2

/-!
# Hash-and-sign (Theorem 13.1): the parses of the routines of `B_S` on any query

The routines of the signature adversary `B_S` (`Def_Foundations_HashSign_SProgs`, `SProgs2`) parse
frames of their queries with the program `rdN o x d n` of `Def_Foundations_ElGamal_Machines`, whose
law the library states for well-formed words `frame u ++ r`. This file proves its law on **every**
word of fewer than `n` bits (`run_rdN_gen`): it reads cslib's `unframe` (the word framed at the
start) and leaves `dropFrame` (what follows the frame). Hence the parsed words of the routines are
explicit functions of the query `b` only (`C = take (L + 1) b`):

* `pkF_gen`: the key of channel `4` is `unframe (dropFrame C)` (the second frame);
* `mF_gen`, `rF_gen`: the message and rest of channel `3` are `unframe C` and `dropFrame C`,
  whatever the handler state.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

theorem length_dropFrame_le : ∀ w : List Bool, (MultiTapeTM.dropFrame w).length ≤ w.length
  | [] => by simp [MultiTapeTM.dropFrame]
  | [true] => by simp [MultiTapeTM.dropFrame]
  | false :: v => by simp [MultiTapeTM.dropFrame]
  | true :: b :: v => by
    have := length_dropFrame_le v
    simp only [MultiTapeTM.dropFrame, List.length_cons]
    omega

section Rd

variable {k : ℕ} {o x d : Fin k}

/-- The loop of `rdN` on any word of fewer than `n` bits. -/
theorem run_rdLoop_gen (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) :
    ∀ (w : List Bool) (n : ℕ) (s : Store k), s x = w → s d = [] → w.length < n →
      run (rdLoop o x d n) s = Function.update (Function.update (Function.update s o
        (s o ++ MultiTapeTM.unframe w)) x (MultiTapeTM.dropFrame w)) d [true]
  | [], n + 1, s, hx, hd, _ => by
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_pos hd, run_ifBit, hx]
    simp only [hd_nil, Bool.false_eq_true, if_false, run_seq, run_prim]
    rw [run_rdLoop_done n _ (by simp [Prim.apply])]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Prim.apply, hd, Function.update_of_ne hxd.symm]
    · by_cases hx' : i = x
      · subst hx'; simp [Prim.apply, hi, hx, MultiTapeTM.dropFrame]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hi, hx', MultiTapeTM.unframe]
        · simp [Prim.apply, hi, hx', ho]
  | false :: v, n + 1, s, hx, hd, _ => by
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_pos hd, run_ifBit, hx]
    simp only [hd_cons, Bool.false_eq_true, if_false, run_seq, run_prim]
    rw [run_rdLoop_done n _ (by simp [Prim.apply])]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Prim.apply, hd, Function.update_of_ne hxd.symm]
    · by_cases hx' : i = x
      · subst hx'; simp [Prim.apply, hi, hx, MultiTapeTM.dropFrame]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hi, hx', MultiTapeTM.unframe]
        · simp [Prim.apply, hi, hx', ho]
  | [true], n + 1, s, hx, hd, hn => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_pos hd, run_ifBit, hx]
    simp only [hd_cons, if_true, run_seq, run_prim]
    rw [run_rdLoop_gen hox hod hxd [] (n + 1) _ (by simp [Prim.apply, hox.symm, hx])
      (by simp [Prim.apply, hod.symm, hxd.symm, hd]) (by simp)]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Prim.apply]
    · by_cases hx' : i = x
      · subst hx'; simp [Prim.apply, hi, MultiTapeTM.dropFrame]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hi, hx', hox, hx, MultiTapeTM.unframe]
        · simp [Prim.apply, hi, hx', ho]
  | true :: b :: v, n + 1, s, hx, hd, hn => by
    rw [rdLoop, run_seq, rdStep, run_ifBlank, if_pos hd, run_ifBit, hx]
    simp only [hd_cons, if_true, run_seq, run_prim]
    rw [run_rdLoop_gen hox hod hxd v n _ (by simp [Prim.apply, hox.symm, hx])
      (by simp [Prim.apply, hod.symm, hxd.symm, hd]) (by simp at hn; omega)]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Prim.apply]
    · by_cases hx' : i = x
      · subst hx'; simp [Prim.apply, hi, MultiTapeTM.dropFrame]
      · by_cases ho : i = o
        · subst ho; simp [Prim.apply, hi, hx', hox, hx, MultiTapeTM.unframe]
        · simp [Prim.apply, hi, hx', ho]

/-- **`rdN` on any word of fewer than `n` bits**: it reads `unframe` and leaves `dropFrame`. -/
theorem run_rdN_gen (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) (n : ℕ) (s : Store k)
    (hd : s d = []) (hn : (s x).length < n) :
    run (rdN o x d n) s = Function.update (Function.update s o
      (s o ++ MultiTapeTM.unframe (s x))) x (MultiTapeTM.dropFrame (s x)) := by
  rw [rdN, run_seq, run_rdLoop_gen hox hod hxd (s x) n s rfl hd hn, run_prim]
  funext i
  by_cases hi : i = d
  · subst hi; simp [Prim.apply, hd, hod.symm, hxd.symm]
  · simp [Prim.apply, hi]

end Rd

/-- **The key parsed by channel 4**: the second frame of the query's prefix. -/
theorem pkF_gen (L N : ℕ) (b st : List Bool) (hLN : L + 1 < N) :
    pkF L N b st = MultiTapeTM.unframe (MultiTapeTM.dropFrame (b.take (L + 1))) := by
  have hC : (b.take (L + 1)).length < N := lt_of_le_of_lt (List.length_take_le _ _) hLN
  unfold pkF parseI
  simp only [run_seq, run_prim]
  rw [run_rdN_gen (o := (4 : Fin 42)) (x := 3) (d := 5) (by decide) (by decide) (by decide) N _
    (by simp [Prim.apply, lv]) (by simpa [Prim.apply] using hC)]
  rw [run_rdN_gen (o := (6 : Fin 42)) (x := 3) (d := 5) (by decide) (by decide) (by decide) N _
    (by simp [Prim.apply, lv]) (by
      simp only [Prim.apply, Function.update_self]
      exact lt_of_le_of_lt (length_dropFrame_le _) (by simpa using hC))]
  simp [Prim.apply, lv]

/-- **The message and the rest parsed by channel 3**: `unframe` and `dropFrame` of the query's
prefix. -/
theorem mF_rF_gen (pwH : List Bool) (L N : ℕ) (b Λ pk : List Bool) (hΛ : Λ.length ≤ N)
    (hLN : L + 1 < N) :
    mF pwH L N b (encodeTuple [Λ, pk]) = MultiTapeTM.unframe (b.take (L + 1)) ∧
      rF pwH L N b (encodeTuple [Λ, pk]) = MultiTapeTM.dropFrame (b.take (L + 1)) := by
  have hC : (b.take (L + 1)).length < N := lt_of_le_of_lt (List.length_take_le _ _) hLN
  unfold mF rF parseO
  simp only [run_seq, run_prim]
  have e39 := run_preO pwH L N b Λ pk hΛ 39 (by decide)
  have e8 := run_preO pwH L N b Λ pk hΛ 8 (by decide)
  have e5 := run_preO pwH L N b Λ pk hΛ 5 (by decide)
  rw [run_rdN_gen (o := (8 : Fin 42)) (x := 7) (d := 5) (by decide) (by decide) (by decide) N _
    (by simp [Prim.apply, e5, lv]) (by simpa [Prim.apply, e39, lv] using hC)]
  constructor
  · simp [Prim.apply, e8, e39, lv]
  · simp [Prim.apply, e39, lv]

end Foundations.HashSignS
