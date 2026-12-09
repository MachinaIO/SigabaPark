import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.FrameOut
import SigabaNeoStd.Machines.Inline.ProgRoutine

/-!
# The handler routines of the stream-cipher reduction

Boneh–Shoup (v0.6), proof of Theorem 3.1, Figure 3.4 (p. 51): the PRG adversary `B` answers the
query `(m₀, m₁)` of the semantic-security adversary with `r[0 .. v − 1] ⊕ m_b`, `r` its PRG
challenge. This file builds the routines of `HandlerKit` (`Def_Foundations_StreamCipher_Reduction`)
that do this inside the inlined machine: `handlerKit λ λ' ℓ L`, with `17` scratch tapes.

**The program** `handlerP N b : XProg 20` (`N = guard L = 4 L + 2`, the length of a valid query
`encodeTuple [m₀, m₁]` with `|m₀| = |m₁| ≤ L` is at most `N`), on the tapes query `0`, answer `1`,
state `2` of the inlining kit's `layout` and scratch tapes `3 … 19`:

1. if the state tape is blank (already answered), do nothing;
2. the length guard `leP N` (framed on the query, a flag and a scratch tape);
3. if `|q| ≤ N`: `copyP N` (framed on 5 tapes) copies the query onto tape `3` by `N` unrolled steps
   `pop D T; snocHead C T`, so that the **static** length bound of tape `3` is `N`, not `|q|`;
4. `restP b`, framed on tapes `1 … 15` (not the query tape), so its static cost is a constant:
   save `C`, parse two frames `M₀, M₁` (`unfrP`), re-encode them (`frameApP`) and compare with the
   saved query (`V`), compare the zeroed words (`E`: `|M₀| = |M₁|`); if `V` and `E`, parse the
   state `(params', r)` and write `M_b ⊕ r` (`carry xorOp`), which erases the state; clear the
   scratch tapes.

If `V` holds, the query is `encodeTuple [M₀, M₁]`; if the query is `encodeTuple [a, a']`, the parse
gives exactly `a, a'` (`run_map_unfrP`), so `V` holds. Hence invalid queries change nothing.

**Main results.**

* `restP_valid`, `restP_invalid`, `run_handler_blank`, `run_handler_long`, `run_handler_short`:
  the pure semantics; `law_handlerP`: the law of the program on `layout q [] (encSt st)` is the
  step of `redOracle p b` mapped through `layout`.
* `runsIn_ofXProg`: a compiled framed program (`Routine.ofXProg p ℓ`, any clock `ℓ`) halts within
  `timeBoundT p ℓ'` for any per-tape bounds `ℓ'` its words fit (the routine is fixed, the bound
  follows the actual tape lengths).
* `timeBoundT_handlerP`: from a query of `x` bits and a state of at most `S` bits the static bound
  is at most `hA N S b + (6 N + 24) x`, where `hA` contains the (constant) static cost of
  `restP b` at all tapes `≤ N + S`.
* `handlerKit`: the kit, with `q₀ = kitQ₀ = hA N S false + hA N S true` (`S = stBound`) and
  `q₁ = kitQ₁ = 6 N + 24`.
-/

namespace Foundations

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib

namespace StreamCipher

namespace Handler

open OTP

/-! ### Small store lemmas -/

/-- The zeroing digit operation (every digit becomes `false`). -/
def zeroOp : DigitOp := fun _ _ c => (false, c)

theorem carryOp_zeroOp (a b : List Bool) :
    (carryOp zeroOp a b).2 = List.replicate a.length false := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp [carryOp, zeroOp, ih, List.replicate_succ]

/-- Clear the listed tapes. -/
def clearsP {k : ℕ} (i : Fin k) : List (Fin k) → Prog k
  | [] => .prim (.clear i)
  | j :: js => .seq (.prim (.clear i)) (clearsP j js)

theorem run_clearsP {k : ℕ} (i : Fin k) : ∀ (js : List (Fin k)) (s : Store k),
    Prog.run (clearsP i js) s = fun t => if t = i ∨ t ∈ js then [] else s t
  | [], s => by
    funext t
    simp only [clearsP, Prog.run_prim, Prim.apply, Function.update_apply, List.not_mem_nil,
      or_false]
  | j :: js, s => by
    funext t
    simp only [clearsP, Prog.run_seq, Prog.run_prim, Prim.apply, run_clearsP j js,
      Function.update_apply, List.mem_cons]
    by_cases h1 : t = i <;> by_cases h2 : t = j <;> by_cases h3 : t ∈ js <;> simp [h1, h2, h3]

theorem wfB_clearsP {k : ℕ} (i : Fin k) : ∀ js, (clearsP i js).wfB = true
  | [] => rfl
  | j :: js => by simp [clearsP, Prog.wfB, wfB_clearsP j js]

theorem coinFreeB_clearsP {k : ℕ} (i : Fin k) : ∀ js, (clearsP i js).coinFreeB = true
  | [] => rfl
  | j :: js => by simp [clearsP, Prog.coinFreeB, coinFreeB_clearsP j js]

/-! ### The validity check and the answer, on 15 tapes

Tapes: `0` answer, `1` state, `2` the (copied) query `C`, `3` its saved copy `C'`, `4`, `5` the
parsed words `M₀`, `M₁`, `6` counter, `7` flag, `8` the re-encoding `R`, `9` validity `V`,
`10`, `11` the zeroed words, `12` the length test `E`, `13`, `14` the parsed state. -/

/-- Read the first frame of tape `src` onto tape `dst` (counter `6`, flag `7`), then clear the
counter and the flag. -/
def parseP (src dst : Fin 15) : Prog 15 :=
  .seq (Prog.map ![src, dst, 6, 7] Prog.unfrP) (.seq (.prim (.clear 6)) (.prim (.clear 7)))

theorem run_parseP_exact {src dst : Fin 15} (hu : Function.Injective ![src, dst, 6, 7])
    (s : Store 15) (w r : List Bool) (h0 : s src = Turing.MultiTapeTM.frame w ++ r)
    (h7 : s 7 = []) :
    Prog.run (parseP src dst) s =
      Function.update (Function.update (Function.update (Function.update
        (Function.update s src r) dst (s dst ++ w)) 6 []) 6 []) 7 [] := by
  simp only [parseP, Prog.run_seq, Prog.run_prim, Prim.apply]
  rw [Kit.run_map_unfrP hu s w r h0 h7]
  rfl

theorem run_parseP_other {src dst : Fin 15} (hu : Function.Injective ![src, dst, 6, 7])
    (s : Store 15) (t : Fin 15) (h1 : t ≠ src) (h2 : t ≠ dst) (h6 : t ≠ 6) (h7 : t ≠ 7) :
    Prog.run (parseP src dst) s t = s t := by
  simp only [parseP, Prog.run_seq, Prog.run_prim, Prim.apply, Function.update_apply, h6, h7,
    ite_false]
  rw [Prog.run_map hu]
  refine extend_apply_of_not_mem _ _ fun m => ?_
  fin_cases m <;> simp [Ne.symm h1, Ne.symm h2, Ne.symm h6, Ne.symm h7]

theorem run_parseP_6 (src dst : Fin 15) (s : Store 15) : Prog.run (parseP src dst) s 6 = [] := by
  simp [parseP, Prog.run_seq, Prog.run_prim, Prim.apply, Function.update_apply]

theorem run_parseP_7 (src dst : Fin 15) (s : Store 15) : Prog.run (parseP src dst) s 7 = [] := by
  simp [parseP, Prog.run_seq, Prog.run_prim, Prim.apply, Function.update_apply]

theorem pmf_pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have : a ∈ (PMF.pure b).support := h ▸ (PMF.mem_support_pure_iff a a).mpr rfl
  simpa using this

/-- Append the frame of tape `a` to tape `r` (scratch `6`, counter `7`). -/
def fapP (r a : Fin 15) : Prog 15 := XProg.flat (XProg.frameApP r a 6 7)

theorem run_fapP {r a : Fin 15} (hra : r ≠ a) (hr6 : r ≠ 6) (hr7 : r ≠ 7) (ha6 : a ≠ 6)
    (ha7 : a ≠ 7) (s : Store 15) (h6 : s 6 = []) (h7 : s 7 = []) :
    Prog.run (fapP r a) s = Function.update s r (s r ++ Turing.MultiTapeTM.frame (s a)) := by
  have h := XProg.law_frameApP hra hr6 hr7 ha6 ha7 (by decide) s h6 h7
  rw [Kit.law_eq_run_flat_of_coinFree (XProg.frameApP r a 6 7) rfl] at h
  exact pmf_pure_inj h

/-- Steps 1–6: save `C`, parse two words, re-encode them, compare, compare the lengths. -/
def frontP : Prog 15 :=
  .seq (.prim (.copy 3 2)) <| .seq (parseP 2 4) <| .seq (parseP 2 5) <|
  .seq (fapP 8 4) <| .seq (fapP 8 5) <| .seq (.prim (.eq 8 3 9)) <|
  .seq (.prim (.copy 10 4)) <| .seq (.prim (.carry zeroOp 10 10)) <|
  .seq (.prim (.copy 11 5)) <| .seq (.prim (.carry zeroOp 11 11)) <| .prim (.eq 10 11 12)

/-- The answer: parse the state `(params', r)`, write `M_b ⊕ r`. -/
def ansP (b : Bool) : Prog 15 :=
  .seq (parseP 1 13) <| .seq (parseP 1 14) <|
  .seq (.prim (.copy 0 (if b then 5 else 4))) <| .prim (.carry xorOp 0 14)

/-- The no-op of the branches. -/
def skipP : Prog 15 := .prim (.clear 6)

/-- Clear the scratch tapes `2 … 14`. -/
def cleanP : Prog 15 := clearsP 2 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- **The framed part of the handler.** -/
def restP (b : Bool) : Prog 15 :=
  .seq frontP <| .seq (.ifBit 9 (.ifBit 12 (ansP b) skipP) skipP) cleanP

/-- The input of `restP`: the state `w` on tape `1`, the query `c` on tape `2`. -/
def restIn (w c : List Bool) : Store 15 := fun j => if j = 1 then w else if j = 2 then c else []

/-- The output of `restP`: the answer `a` on tape `0`, the state `w` on tape `1`. -/
def restOut (a w : List Bool) : Store 15 := fun j => if j = 0 then a else if j = 1 then w else []

/-- The store after `frontP`. -/
def frontOut (w c x M₀ M₁ : List Bool) : Store 15 := fun j =>
  if j = 0 then [] else if j = 1 then w else if j = 2 then x else if j = 3 then c
  else if j = 4 then M₀ else if j = 5 then M₁
  else if j = 8 then [] ++ Turing.MultiTapeTM.frame M₀ ++ Turing.MultiTapeTM.frame M₁
  else if j = 9 then [decide ([] ++ Turing.MultiTapeTM.frame M₀ ++ Turing.MultiTapeTM.frame M₁ = c)]
  else if j = 10 then List.replicate M₀.length false
  else if j = 11 then List.replicate M₁.length false
  else if j = 12 then [decide (List.replicate M₀.length false = List.replicate M₁.length false)]
  else []

theorem inj24 : Function.Injective (![2, 4, 6, 7] : Fin 4 → Fin 15) := by decide
theorem inj25 : Function.Injective (![2, 5, 6, 7] : Fin 4 → Fin 15) := by decide
theorem inj113 : Function.Injective (![1, 13, 6, 7] : Fin 4 → Fin 15) := by decide
theorem inj114 : Function.Injective (![1, 14, 6, 7] : Fin 4 → Fin 15) := by decide

theorem frontP_run (w c : List Bool) : ∃ x M₀ M₁,
    Prog.run frontP (restIn w c) = frontOut w c x M₀ M₁ ∧
      ∀ a a', c = encodeTuple [a, a'] → M₀ = a ∧ M₁ = a' := by
  set s1 := Function.update (restIn w c) 3 (restIn w c 2) with hs1
  set s2 := Prog.run (parseP 2 4) s1 with hs2
  set s3 := Prog.run (parseP 2 5) s2 with hs3
  have o2 : ∀ t : Fin 15, t ≠ 2 → t ≠ 4 → t ≠ 6 → t ≠ 7 → s2 t = s1 t :=
    fun t => run_parseP_other inj24 s1 t
  have o3 : ∀ t : Fin 15, t ≠ 2 → t ≠ 5 → t ≠ 6 → t ≠ 7 → s3 t = s2 t :=
    fun t => run_parseP_other inj25 s2 t
  have e6 : s3 6 = [] := run_parseP_6 _ _ _
  have e7 : s3 7 = [] := run_parseP_7 _ _ _
  have h3def : ∀ a a' : List Bool, s2 2 = Turing.MultiTapeTM.frame a' ++ [] → s2 7 = [] →
      s3 = Function.update (Function.update (Function.update (Function.update
        (Function.update s2 2 []) 5 (s2 5 ++ a')) 6 []) 6 []) 7 [] :=
    fun a a' h h' => run_parseP_exact inj25 s2 a' [] h h'
  clear_value s3
  refine ⟨s3 2, s3 4, s3 5, ?_, ?_⟩
  · simp only [frontP, Prog.run_seq, Prog.run_prim, Prim.apply]
    rw [← hs1, ← hs2, ← hs3]
    rw [run_fapP (by decide) (by decide) (by decide) (by decide) (by decide) _ e6 e7]
    rw [run_fapP (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [Function.update_apply, e6])
      (by simp [Function.update_apply, e7])]
    have e0 : s3 0 = [] := by
      rw [o3 0 (by decide) (by decide) (by decide) (by decide),
        o2 0 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have e1 : s3 1 = w := by
      rw [o3 1 (by decide) (by decide) (by decide) (by decide),
        o2 1 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have e3 : s3 3 = c := by
      rw [o3 3 (by decide) (by decide) (by decide) (by decide),
        o2 3 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have e4 : s3 4 = s2 4 := o3 4 (by decide) (by decide) (by decide) (by decide)
    have e8 : s3 8 = [] := by
      rw [o3 8 (by decide) (by decide) (by decide) (by decide),
        o2 8 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have eo : ∀ t : Fin 15, 13 ≤ t.val → s3 t = [] := by
      intro t ht
      rw [o3 t (by intro h; subst h; simp at ht) (by intro h; subst h; simp at ht)
        (by intro h; subst h; simp at ht) (by intro h; subst h; simp at ht),
        o2 t (by intro h; subst h; simp at ht) (by intro h; subst h; simp at ht)
        (by intro h; subst h; simp at ht) (by intro h; subst h; simp at ht)]
      simp only [hs1, restIn, Function.update_apply]
      rw [if_neg (by intro h; subst h; simp at ht), if_neg (by intro h; subst h; simp at ht),
        if_neg (by intro h; subst h; simp at ht)]
    have e9 : s3 9 = [] := by
      rw [o3 9 (by decide) (by decide) (by decide) (by decide),
        o2 9 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have e10 : s3 10 = [] := by
      rw [o3 10 (by decide) (by decide) (by decide) (by decide),
        o2 10 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have e11 : s3 11 = [] := by
      rw [o3 11 (by decide) (by decide) (by decide) (by decide),
        o2 11 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    have e12 : s3 12 = [] := by
      rw [o3 12 (by decide) (by decide) (by decide) (by decide),
        o2 12 (by decide) (by decide) (by decide) (by decide)]; simp [hs1, restIn]
    funext t
    fin_cases t <;>
      simp [frontOut, Function.update_apply, e0, e1, e3, e6, e7, e8, e9, e10, e11, e12,
        eo 13 (by decide), eo 14 (by decide), carryOp_zeroOp]
  · intro a a' hc
    have h2 := run_parseP_exact inj24 s1 a (Turing.MultiTapeTM.frame a' ++ [])
      (by simp [hs1, restIn, hc, Prog.encodeTuple_cons, Prog.encodeTuple_nil]) (by simp [hs1, restIn])
    have h3 := h3def a a' (by rw [hs2, h2]; simp [Function.update_apply]) (by rw [hs2, h2]; simp)
    refine ⟨?_, ?_⟩
    · rw [o3 4 (by decide) (by decide) (by decide) (by decide), hs2, h2]
      simp [Function.update_apply, hs1, restIn]
    · rw [h3, hs2, h2]
      simp [Function.update_apply, hs1, restIn]

theorem encodeTuple_two (a a' : List Bool) :
    encodeTuple [a, a'] = Turing.MultiTapeTM.frame a ++ Turing.MultiTapeTM.frame a' := by
  rw [Prog.encodeTuple_cons, Prog.encodeTuple_single]

/-- **`restP` on an invalid query** (not a pair of words of equal lengths): nothing changes. -/
theorem restP_invalid (b : Bool) (w c : List Bool)
    (h : ¬ ∃ a a', c = encodeTuple [a, a'] ∧ a.length = a'.length) :
    Prog.run (restP b) (restIn w c) = restOut [] w := by
  obtain ⟨x, M₀, M₁, hf, -⟩ := frontP_run w c
  simp only [restP, Prog.run_seq]
  rw [hf]
  have hne : ¬ (hd (frontOut w c x M₀ M₁ 9) = true ∧ hd (frontOut w c x M₀ M₁ 12) = true) := by
    rintro ⟨h9, h12⟩
    apply h
    simp only [frontOut, hd] at h9 h12
    simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true, List.headD_cons,
      decide_eq_true_eq, List.nil_append] at h9 h12
    refine ⟨M₀, M₁, by rw [encodeTuple_two, h9], ?_⟩
    simpa using congrArg List.length h12
  have hskip : Prog.run (Prog.ifBit 9 (Prog.ifBit 12 (ansP b) skipP) skipP)
      (frontOut w c x M₀ M₁) = Prog.run skipP (frontOut w c x M₀ M₁) := by
    simp only [Prog.run_ifBit]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hne
    · rfl
    · rfl
  rw [hskip, cleanP, run_clearsP]
  funext t
  fin_cases t <;> simp [skipP, Prog.run_prim, Prim.apply, frontOut, restOut]

/-- **`restP` on a valid query** `encodeTuple [a, a']` (`|a| = |a'|`) with the state
`(params', r)`: the answer `M_b ⊕ r`, the state erased. -/
theorem restP_valid (pG : PRG.Params) (b : Bool) (r a a' : List Bool) (hl : a.length = a'.length) :
    Prog.run (restP b) (restIn (PRG.challengeWord pG r) (encodeTuple [a, a'])) =
      restOut (xorWord (if b then a' else a) r) [] := by
  obtain ⟨x, M₀, M₁, hf, hex⟩ := frontP_run (PRG.challengeWord pG r) (encodeTuple [a, a'])
  obtain ⟨rfl, rfl⟩ := hex a a' rfl
  simp only [restP, Prog.run_seq]
  rw [hf]
  have h9 : hd (frontOut (PRG.challengeWord pG r) (encodeTuple [M₀, M₁]) x M₀ M₁ 9) = true := by
    simp [frontOut, hd, encodeTuple_two]
  have h12 : hd (frontOut (PRG.challengeWord pG r) (encodeTuple [M₀, M₁]) x M₀ M₁ 12) = true := by
    simp [frontOut, hd, hl]
  rw [Prog.run_ifBit, if_pos h9, Prog.run_ifBit, if_pos h12]
  simp only [ansP, Prog.run_seq, Prog.run_prim]
  rw [run_parseP_exact inj113 _ (PRG.paramsWord pG) (Turing.MultiTapeTM.frame r ++ [])
    (by simp [frontOut, PRG.challengeWord, encodeTuple_two]) (by simp [frontOut])]
  rw [run_parseP_exact inj114 _ r [] (by simp [Function.update_apply, frontOut])
    (by simp [Function.update_apply])]
  rw [cleanP, run_clearsP]
  funext t
  cases b <;> fin_cases t <;> simp [Prim.apply, Function.update_apply, frontOut, restOut, xorWord]

/-! ### Copying a short query onto a tape of bounded static length, on 5 tapes

Tapes: `0` the query, `1` a copy `D`, `2` one-bit buffer `T`, `3` the target `C`, `4` the length
flag. -/

/-- `n` unrolled steps `pop D T; snocHead C T`, then clear `T`. -/
def copyN : ℕ → Prog 5
  | 0 => .prim (.clear 2)
  | n + 1 => .seq (.prim (.pop 1 2)) (.seq (.prim (.snocHead 3 2)) (copyN n))

theorem run_copyN : ∀ (n : ℕ) (s : Store 5), Prog.run (copyN n) s =
    Function.update (Function.update (Function.update s 1 ((s 1).drop n)) 3
      (s 3 ++ (s 1).take n)) 2 []
  | 0, s => by
    funext t
    fin_cases t <;> simp [copyN, Prog.run_prim, Prim.apply, Function.update_apply]
  | n + 1, s => by
    simp only [copyN, Prog.run_seq, Prog.run_prim]
    rw [run_copyN n]
    funext t
    rcases h : s 1 with _ | ⟨x, l⟩ <;>
      fin_cases t <;> simp [Prim.apply, Function.update_apply, h]

/-- Clear the flag, copy the query to `D`, move `N` bits of `D` to `C`, clear `D` and `T`. -/
def copyP (N : ℕ) : Prog 5 :=
  .seq (.prim (.clear 4)) <| .seq (.prim (.copy 1 0)) <| .seq (copyN N) <|
  .seq (.prim (.clear 1)) (.prim (.clear 2))

theorem run_copyP (N : ℕ) (s : Store 5) : Prog.run (copyP N) s =
    Function.update (Function.update (Function.update (Function.update s 4 []) 1 []) 3
      (s 3 ++ (s 0).take N)) 2 [] := by
  simp only [copyP, Prog.run_seq, Prog.run_prim]
  rw [run_copyN]
  funext t
  fin_cases t <;> simp [Prim.apply, Function.update_apply]

/-! ### The handler program on 20 tapes

Tapes: `0` query, `1` answer, `2` state (the layout of the inlining kit), `3` the copied query
`C`, `4 … 15` scratch of `restP`, `16` length flag, `17` scratch of the length guard, `18`, `19`
the copy buffers. -/

/-- The tapes of the length guard: the query, the flag, the scratch. -/
def e1 : Fin 3 ↪ Fin 20 := ⟨![0, 16, 17], by decide⟩

/-- The tapes of the copy: query, `D`, `T`, `C`, flag. -/
def e3 : Fin 5 ↪ Fin 20 := ⟨![0, 18, 19, 3, 16], by decide⟩

/-- The tapes of `restP`: `1 … 15`. -/
def e2 : Fin 15 ↪ Fin 20 :=
  ⟨fun j => ⟨j.val + 1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- **The handler** for the bit `b`, with the length guard `N`. -/
def handlerP (N : ℕ) (b : Bool) : XProg 20 :=
  .ifBlank 2 (.prog (.prim (.clear 17))) <|
  .seq (.frame e1 (.prog (Prog.leP N))) <|
  .ifBit 16 (.seq (.frame e3 (.prog (copyP N))) (.frame e2 (.prog (restP b))))
    (.prog (.prim (.clear 16)))

theorem e2_apply (j : Fin 15) : e2 j = ⟨j.val + 1, by omega⟩ := rfl

theorem extend_e2 (g : Store 15) (f : Store 20) (t : Fin 20) :
    Function.extend e2 g f t =
      if h : 1 ≤ t.val ∧ t.val ≤ 15 then g ⟨t.val - 1, by omega⟩ else f t := by
  split_ifs with h
  · have ht : e2 ⟨t.val - 1, by omega⟩ = t := Fin.ext (by show t.val - 1 + 1 = t.val; omega)
    conv_lhs => rw [← ht]
    exact e2.injective.extend_apply g f _
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨a, rfl⟩
    exact h ⟨by show 1 ≤ a.val + 1; omega, by show a.val + 1 ≤ 15; omega⟩

/-- The store of the handler (the inlining kit's `layout`). -/
abbrev lay (q a w : List Bool) : Store 20 := layout (m := 17) q a w

theorem run_handler_blank (N : ℕ) (b : Bool) (q : List Bool) :
    Prog.run (XProg.flat (handlerP N b)) (lay q [] []) = lay q [] [] := by
  simp only [handlerP, XProg.flat, Prog.run_ifBlank]
  rw [if_pos (by simp [layout])]
  funext t
  simp only [Prog.run_prim, Prim.apply, Function.update_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem run_leg (N : ℕ) (q w : List Bool) :
    Prog.run (Prog.map e1 (Prog.leP N)) (lay q [] w) =
      Function.update (lay q [] w) 16 (if q.length ≤ N then [true] else []) := by
  rw [Prog.run_map e1.injective, Prog.run_leP, extend_update e1.injective,
    extend_update e1.injective, extend_comp_self]
  funext t
  simp only [Function.update_apply]
  have h0 : (lay q [] w ∘ e1) 0 = q := rfl
  rw [h0]
  by_cases h : t = e1 2
  · rw [if_pos h, if_neg (by rw [h]; decide)]
    rw [h]; rfl
  · rw [if_neg h]
    rfl

theorem run_handler_long (N : ℕ) (b : Bool) (q w : List Bool) (hw : w ≠ [])
    (hq : N < q.length) :
    Prog.run (XProg.flat (handlerP N b)) (lay q [] w) = lay q [] w := by
  simp only [handlerP, XProg.flat, Prog.run_ifBlank, Prog.run_seq]
  rw [if_neg (by simpa [layout] using hw), run_leg, if_neg (by omega), Prog.run_ifBit,
    if_neg (by simp [hd])]
  funext t
  simp only [Prog.run_prim, Prim.apply, Function.update_apply]
  split_ifs with h1 h2 <;> subst_vars <;> rfl

theorem run_handler_short (N : ℕ) (b : Bool) (q w a w' : List Bool) (hw : w ≠ [])
    (hq : q.length ≤ N) (hr : Prog.run (restP b) (restIn w q) = restOut a w') :
    Prog.run (XProg.flat (handlerP N b)) (lay q [] w) = lay q a w' := by
  simp only [handlerP, XProg.flat, Prog.run_ifBlank, Prog.run_seq]
  rw [if_neg (by simpa [layout] using hw), run_leg, if_pos hq, Prog.run_ifBit,
    if_pos (by simp [hd]), Prog.run_seq, Prog.run_map e3.injective, run_copyP,
    extend_update e3.injective, extend_update e3.injective, extend_update e3.injective,
    extend_update e3.injective, extend_comp_self, Prog.run_map e2.injective]
  set G := Function.update (Function.update (Function.update (Function.update
    (Function.update (lay q [] w) 16 [true]) (e3 4) []) (e3 1) [])
    (e3 3) ((Function.update (lay q [] w) 16 [true] ∘ e3) 3 ++
      ((Function.update (lay q [] w) 16 [true] ∘ e3) 0).take N)) (e3 2) [] with hG
  have hin : G ∘ e2 = restIn w q := by
    funext j
    fin_cases j <;>
      simp [hG, e2_apply, e3, Function.update_apply, layout, restIn, List.take_of_length_le hq,
        Fin.ext_iff]
  rw [hin, hr]
  funext t
  rw [extend_e2]
  fin_cases t <;>
    simp [hG, e3, Function.update_apply, layout, restOut, Fin.ext_iff]

/-! ### Well-formedness and coin-freeness -/

theorem coinFreeB_copyN : ∀ n, (copyN n).coinFreeB = true
  | 0 => rfl
  | n + 1 => by simp [copyN, Prog.coinFreeB, coinFreeB_copyN n]

theorem wfB_copyN : ∀ n, (copyN n).wfB = true
  | 0 => rfl
  | n + 1 => by simp [copyN, Prog.wfB, wfB_copyN n]

theorem restP_coinFreeB (b : Bool) : (restP b).coinFreeB = true := by
  cases b <;> decide

theorem restP_wfB (b : Bool) : (restP b).wfB = true := by
  cases b <;> decide

theorem handlerP_coinFree (N : ℕ) (b : Bool) : (handlerP N b).CoinFree := by
  have h1 := Prog.coinFree_leP N
  simp only [Prog.CoinFree] at h1
  simp [handlerP, XProg.CoinFree, XProg.coinFreeB, Prog.coinFreeB, copyP, coinFreeB_copyN,
    restP_coinFreeB, h1]

theorem handlerP_wf (N : ℕ) (b : Bool) : (handlerP N b).WF := by
  refine ⟨trivial, Prog.wf_leP N, ⟨Prog.wf_of_wfB ?_, Prog.wf_of_wfB (restP_wfB b)⟩, trivial⟩
  simp [copyP, Prog.wfB, wfB_copyN]

/-! ### Static bounds -/

theorem lenBoundT_copyN_3 : ∀ (n : ℕ) (ℓ : Fin 5 → ℕ), Prog.lenBoundT (copyN n) ℓ 3 ≤ ℓ 3 + n
  | 0, ℓ => by simp [copyN, Prog.lenBoundT, Prim.lenT, Function.update_apply]
  | n + 1, ℓ => by
    simp only [copyN, Prog.lenBoundT]
    refine (lenBoundT_copyN_3 n _).trans ?_
    simp [Prim.lenT, Function.update_apply]
    omega

theorem lenBoundT_copyP_3 (N : ℕ) (ℓ : Fin 5 → ℕ) : Prog.lenBoundT (copyP N) ℓ 3 ≤ ℓ 3 + N := by
  have h := lenBoundT_copyN_3 N (Prim.lenT (.copy 1 0) (Prim.lenT (.clear 4) ℓ))
  simp only [copyP, Prog.lenBoundT, Prim.lenT, Function.update_apply] at h ⊢
  simpa using h

theorem ubp_copyN : ∀ (n M : ℕ),
    Prog.UBP (copyN n) M ((2 * n + 1) * (2 * (M + n + 1) + 3)) (M + n)
  | 0, M => (Prog.ubp_prim0 (.clear 2) rfl M).mono (by simp) (by simp)
  | n + 1, M => by
    have h := (Prog.ubp_prim0 (k := 5) (.pop 1 2) rfl M).seq
      ((Prog.ubp_prim (.snocHead 3 2) M).seq (ubp_copyN n (M + 1)))
    refine h.mono ?_ (by omega)
    have e : M + 1 + n + 1 = M + (n + 1) + 1 := by omega
    rw [e]
    have hY : 2 * (M + 1) + 3 ≤ 2 * (M + (n + 1) + 1) + 3 := by omega
    nlinarith

/-- The time of `copyP N` from tapes of at most `M` bits. -/
def copyT (N M : ℕ) : ℕ :=
  2 * (2 * (M + 1) + 3) + (2 * N + 1) * (2 * (M + N + 1) + 3) + 2 * (2 * (M + N + 1) + 3)

theorem ubp_copyP (N M : ℕ) : Prog.UBP (copyP N) M (copyT N M) (M + N) := by
  have h := (Prog.ubp_prim0 (k := 5) (.clear 4) rfl M).seq
    ((Prog.ubp_prim0 (.copy 1 0) rfl M).seq ((ubp_copyN N M).seq
      ((Prog.ubp_prim0 (.clear 1) rfl (M + N)).seq (Prog.ubp_prim0 (.clear 2) rfl (M + N)))))
  exact h.mono (le_of_eq (by unfold copyT; ring)) le_rfl

theorem embedF_of_not_mem {m k : ℕ} (e : Fin m ↪ Fin k) (f : Fin k → ℕ) (g : Fin m → ℕ)
    (t : Fin k) (h : ∀ j, e j ≠ t) : embedF e f g t = f t := by
  rcases embedF_cases e f g t with ⟨_, h'⟩ | ⟨j, hj, _⟩
  · exact h'
  · exact absurd hj (h j)

theorem embedF_le {m k : ℕ} (e : Fin m ↪ Fin k) (f : Fin k → ℕ) (g : Fin m → ℕ) (t : Fin k)
    {M : ℕ} (hf : f t ≤ M) (hg : ∀ j, g j ≤ M) : embedF e f g t ≤ M := by
  rcases embedF_cases e f g t with ⟨_, h'⟩ | ⟨j, _, h'⟩
  · rw [h']; exact hf
  · rw [h']; exact hg j

/-- The per-tape bounds of the handler's start: the query (`x` bits) and the state (`S` bits). -/
def ℓq (x S : ℕ) : Fin 20 → ℕ := fun t => if t = 0 then x else if t = 2 then S else 0

/-- The constant part of the handler's halting bound. -/
def hA (N S : ℕ) (b : Bool) : ℕ :=
  (2 * S + 3) + ((N + 5) * 7 + 1) + (14 + (2 * N + 1) * (2 * N + 7) + 2 * (2 * N + 7)) +
    Prog.timeBoundT (restP b) (fun _ => N + S) + (2 * S + 5) + 2

theorem supB_le_of {k : ℕ} {ℓ : Fin k → ℕ} {M : ℕ} (h : ∀ t, ℓ t ≤ M) : supB ℓ ≤ M :=
  Finset.sup_le fun t _ => h t

/-- **The static halting bound of the handler** is affine in the length of the query. -/
theorem timeBoundT_handlerP (N S : ℕ) (b : Bool) (x : ℕ) :
    XProg.timeBoundT (handlerP N b) (ℓq x S) ≤ hA N S b + (6 * N + 24) * x := by
  set ℓ := ℓq x S with hℓ
  set ℓ1 := embedF e1 ℓ (Prog.lenBoundT (Prog.leP N) (fun j => ℓ (e1 j))) with hℓ1
  set ℓ2 := embedF e3 ℓ1 (Prog.lenBoundT (copyP N) (fun j => ℓ1 (e3 j))) with hℓ2
  have hT : XProg.timeBoundT (handlerP N b) ℓ =
      max (2 * (supB ℓ + 0) + 3) (Prog.timeBoundT (Prog.leP N) (fun j => ℓ (e1 j)) +
        (max (Prog.timeBoundT (copyP N) (fun j => ℓ1 (e3 j)) +
          Prog.timeBoundT (restP b) (fun j => ℓ2 (e2 j))) (2 * (supB ℓ1 + 0) + 3) + 1)) + 1 :=
    rfl
  rw [hT]
  have hℓS : ∀ t, ℓ t ≤ x + S := by
    intro t; simp only [hℓ, ℓq]; split_ifs <;> omega
  have hsup : supB ℓ ≤ x + S := supB_le_of hℓS
  have hle1 : ∀ j, ℓ (e1 j) ≤ x := by
    intro j; fin_cases j <;> simp [hℓ, ℓq, e1]
  have hL := Prog.ubp_leP N x _ hle1
  have hℓ1le : ∀ t, ℓ1 t ≤ x + S + 1 :=
    fun t => embedF_le _ _ _ t ((hℓS t).trans (by omega)) fun j => (hL.2 j).trans (by omega)
  have hℓ1out : ∀ t, (∀ j, e1 j ≠ t) → ℓ1 t = ℓ t := fun t h => embedF_of_not_mem _ _ _ t h
  have hsup1 : supB ℓ1 ≤ x + S + 1 := supB_le_of hℓ1le
  have hle3 : ∀ j, ℓ1 (e3 j) ≤ x + 1 := by
    intro j
    fin_cases j
    · show ℓ1 (e1 0) ≤ _
      rw [hℓ1, embedF_apply_self]; exact hL.2 0
    · show ℓ1 18 ≤ _
      rw [hℓ1out 18 (by intro j; fin_cases j <;> decide)]; simp [hℓ, ℓq]
    · show ℓ1 19 ≤ _
      rw [hℓ1out 19 (by intro j; fin_cases j <;> decide)]; simp [hℓ, ℓq]
    · show ℓ1 3 ≤ _
      rw [hℓ1out 3 (by intro j; fin_cases j <;> decide)]; simp [hℓ, ℓq]
    · show ℓ1 (e1 1) ≤ _
      rw [hℓ1, embedF_apply_self]; exact hL.2 1
  have hC := (ubp_copyP N (x + 1) _ hle3).1
  have hle2 : ∀ j, ℓ2 (e2 j) ≤ N + S := by
    intro j
    by_cases hj : e2 j = 3
    · rw [hj, show (3 : Fin 20) = e3 3 from rfl, hℓ2, embedF_apply_self]
      refine (lenBoundT_copyP_3 N _).trans ?_
      show ℓ1 3 + N ≤ N + S
      rw [hℓ1out 3 (by intro j; fin_cases j <;> decide)]
      simp [hℓ, ℓq]
    · have hj' : j.val + 1 ≠ 3 := fun h => hj (Fin.ext (by simpa [e2_apply] using h))
      have hlt := j.isLt
      rw [hℓ2, embedF_of_not_mem _ _ _ _ (by
        intro i h
        have h' := congrArg Fin.val h
        rw [e2_apply] at h'
        fin_cases i <;> (simp only [e3] at h'; change _ = j.val + 1 at h'; simp at h' <;> omega))]
      rw [hℓ1out _ (by
        intro i h
        have h' := congrArg Fin.val h
        rw [e2_apply] at h'
        fin_cases i <;> (simp only [e1] at h'; change _ = j.val + 1 at h'; simp at h' <;> omega))]
      simp only [hℓ, ℓq, e2_apply, Fin.ext_iff]
      split_ifs <;> omega
  have hR : Prog.timeBoundT (restP b) (fun j => ℓ2 (e2 j)) ≤
      Prog.timeBoundT (restP b) (fun _ => N + S) :=
    Prog.timeBoundT_mono (restP b) (fun j => hle2 j)
  have eL : Prog.leT N x = ((N + 5) * 7 + 1) + (2 * N + 10) * x := by unfold Prog.leT; ring
  have eC : copyT N (x + 1) = (14 + (2 * N + 1) * (2 * N + 7) + 2 * (2 * N + 7)) +
      (4 * N + 10) * x := by unfold copyT; ring
  have eB : (6 * N + 24) * x = 2 * x + (2 * N + 10) * x + (4 * N + 10) * x + 2 * x := by ring
  have h1 := hL.1
  rw [eL] at h1
  rw [eC] at hC
  rw [eB]
  unfold hA
  generalize (2 * N + 10) * x = P at *
  generalize (4 * N + 10) * x = Q at *
  generalize Prog.timeBoundT (restP b) (fun _ => N + S) = R at *
  generalize (14 + (2 * N + 1) * (2 * N + 7) + 2 * (2 * N + 7)) = A at *
  omega

/-! ### Routines with a halting bound read off the actual tape lengths -/

open Turing MultiTapeMachine in
/-- **A compiled framed program halts within `timeBoundT p ℓ'`** for any per-tape bounds `ℓ'` that
its words fit (the routine's own clock `ℓ` plays no role). -/
theorem runsIn_ofXProg {k : ℕ} (p : XProg k) (hp : p.WF) (ℓ ℓ' : Fin k → ℕ)
    (ws₀ : Fin k → List Bool) (hℓ : Fits ws₀ ℓ') :
    (Routine.ofXProg p ℓ).RunsIn (XProg.timeBoundT p ℓ') ws₀ (XProg.law p ws₀) := by
  have h := XProg.compile_runsWordsT p hp [] ℓ' ws₀ [] hℓ Unit
    (fun e : Empty × List Bool => e.1.elim) () ((Routine.ofXProg p ℓ).startCfg ws₀) rfl
    (fun op => op.elim)
  obtain ⟨h1, -⟩ := h
  rw [ProbOracleComp.runWith_sample, PMF.map_comp] at h1
  have key : ((Routine.ofXProg p ℓ).law (XProg.timeBoundT p ℓ')
      ((Routine.ofXProg p ℓ).startCfg ws₀)).map (fun f => f.1.tapes) =
      (XProg.law p ws₀).map (fun a => wordsCfg [] none a []) := by
    have := congrArg (PMF.map Prod.fst) h1
    rw [PMF.map_comp, PMF.map_comp] at this
    exact this
  refine ⟨fun f hf => ?_, ?_⟩
  · have hm : f.1.tapes ∈ ((XProg.law p ws₀).map (fun a => wordsCfg [] none a [])).support := by
      rw [← key]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨f, hf, rfl⟩
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    rw [← ha]
    exact ⟨rfl, fun _ => rfl⟩
  · have := congrArg (PMF.map fun t : Cfg k Bool _ [] => t.workTapes) key
    rw [PMF.map_comp, PMF.map_comp] at this
    exact this

/-! ### The oracle side -/

theorem decodeArgs_two (a a' : List Bool) : decodeArgs 2 (encodeTuple [a, a']) = some [a, a'] := by
  have h : ∃ xs : List (List Bool), xs.length = 2 ∧ encodeTuple xs = encodeTuple [a, a'] :=
    ⟨[a, a'], rfl, rfl⟩
  rw [decodeArgs, dif_pos h]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec h).2)

theorem decodeArgs_eq_some {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hh
  cases h
  exact (Classical.choose_spec hh).2

theorem length_encodeTuple_two (a a' : List Bool) :
    (encodeTuple [a, a']).length = 2 * a.length + 2 * a'.length + 2 := by
  rw [encodeTuple_two, List.length_append, Prog.length_frame, Prog.length_frame]
  ring

/-! ### The handler realizes the oracle -/

section Kit

variable (secBits secBits' seedLen outLen : ℕ)

/-- The length guard: valid queries have at most `4 L + 2` bits. -/
def guard : ℕ := 4 * outLen + 2

/-- **The handler law**: run on the query `q`, the empty answer and the encoded state, the handler
leaves the answer and the new encoded state of `redOracle`. -/
theorem law_handlerP (b : Bool) (o : Fin 1) (q : List Bool) (st : Option (List Bool))
    (hs : InvSt (prgParams secBits' seedLen outLen) st) :
    XProg.law (handlerP (guard outLen) b) (lay q [] (encSt (prgParams secBits' seedLen outLen) st)) =
      (redOracle (params secBits seedLen outLen) b (o, q) st).map
        (fun x => layout q x.1 (encSt (prgParams secBits' seedLen outLen) x.2)) := by
  set pG := prgParams secBits' seedLen outLen
  set p := params secBits seedLen outLen
  rw [Kit.law_eq_run_flat_of_coinFree _ (handlerP_coinFree _ b)]
  rcases st with _ | r
  · simp only [encSt, redOracle]
    rw [run_handler_blank, PMF.pure_map]
  · have hr : r.length = outLen := hs r rfl
    have hw : PRG.challengeWord pG r ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [length_challengeWord] at this
      simp at this
    simp only [encSt, redOracle]
    by_cases hv : ∃ a a', q = encodeTuple [a, a'] ∧ a.length ≤ outLen ∧ a'.length ≤ outLen ∧
        a.length = a'.length
    · obtain ⟨a, a', rfl, ha, ha', hl⟩ := hv
      have hso : streamOracle p b r (o, encodeTuple [a, a']) false =
          PMF.pure (xorWord (if b then a' else a) r, true) := by
        have hc : Cipher.IsMsg p a ∧ Cipher.IsMsg p a' ∧ a.length = a'.length :=
          ⟨isMsg_params.mpr ha, isMsg_params.mpr ha', hl⟩
        simp only [streamOracle, decodeArgs_two, Bool.false_eq_true, ite_false]
        rw [if_pos hc]
      rw [hso, PMF.pure_map, PMF.pure_map]
      rw [run_handler_short _ b _ _ _ [] hw
        (by rw [length_encodeTuple_two]; unfold guard; omega) (restP_valid pG b r a a' hl)]
      rfl
    · have hso : streamOracle p b r (o, q) false = PMF.pure ([], false) := by
        rcases hd : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
        · simp [streamOracle, hd]
        · simp [streamOracle, hd]
        · simp [streamOracle, hd]
        · have hc : ¬ (Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length) :=
            fun ⟨h0, h1, h2⟩ => hv ⟨m₀, m₁, (decodeArgs_eq_some hd).symm, isMsg_params.mp h0,
              isMsg_params.mp h1, h2⟩
          simp only [streamOracle, hd, Bool.false_eq_true, ite_false]
          rw [if_neg hc]
        · simp [streamOracle, hd]
      rw [hso, PMF.pure_map, PMF.pure_map]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hq : guard outLen < q.length
      · rw [run_handler_long _ b q _ hw hq]
      · rw [run_handler_short _ b q _ [] _ hw (by omega) (restP_invalid b _ q ?_)]
        rintro ⟨a, a', rfl, hl⟩
        rw [length_encodeTuple_two] at hq
        unfold guard at hq
        exact hv ⟨a, a', rfl, by omega, by omega, hl⟩

/-- The constant part of the halting bound of the handler kit. -/
def kitQ₀ : ℕ :=
  hA (guard outLen) (stBound (prgParams secBits' seedLen outLen)) false +
    hA (guard outLen) (stBound (prgParams secBits' seedLen outLen)) true

/-- The slope of the halting bound of the handler kit. -/
def kitQ₁ : ℕ := 6 * guard outLen + 24

theorem runsIn_handler (b : Bool) (o : Fin 1) (q : List Bool) (st : Option (List Bool))
    (hs : InvSt (prgParams secBits' seedLen outLen) st) :
    (Routine.ofXProg (handlerP (guard outLen) b) (fun _ => 0)).RunsIn
      (kitQ₀ secBits' seedLen outLen + kitQ₁ outLen * q.length)
      (layout q [] (encSt (prgParams secBits' seedLen outLen) st))
      ((redOracle (params secBits seedLen outLen) b (o, q) st).map
        (fun x => layout q x.1 (encSt (prgParams secBits' seedLen outLen) x.2))) := by
  set pG := prgParams secBits' seedLen outLen
  set ws₀ : Store 20 := lay q [] (encSt pG st) with hws
  have h := runsIn_ofXProg (handlerP (guard outLen) b) (handlerP_wf _ b) (fun _ => 0)
    (fun t => (ws₀ t).length) ws₀ (fun t => le_rfl)
  have hle : (fun t => (ws₀ t).length) ≤ ℓq q.length (stBound pG) := by
    intro t
    have hst := length_encSt_le pG st hs
    simp only [hws, layout, ℓq]
    by_cases h0 : t = 0
    · subst h0; simp
    · by_cases h2 : t = 2
      · subst h2; simpa using hst
      · have h0' : t.val ≠ 0 := fun e => h0 (Fin.ext e)
        have h2' : t.val ≠ 2 := fun e => h2 (Fin.ext e)
        simp only [h0', h2', h0, h2, ite_false]
        split_ifs <;> simp
  have ht := (XProg.timeBoundT_mono _ hle).trans
    (timeBoundT_handlerP (guard outLen) (stBound pG) b q.length)
  have ht' : XProg.timeBoundT (handlerP (guard outLen) b) (fun t => (ws₀ t).length) ≤
      kitQ₀ secBits' seedLen outLen + kitQ₁ outLen * q.length := by
    refine ht.trans ?_
    show _ ≤ hA (guard outLen) (stBound pG) false + hA (guard outLen) (stBound pG) true +
      (6 * guard outLen + 24) * q.length
    cases b <;> omega
  have h' := h.mono ht'
  rw [law_handlerP secBits secBits' seedLen outLen b o q st hs] at h'
  exact h'

end Kit

end Handler

/-- **The handler kit** of the stream-cipher reduction: the routine of `handlerP (4 L + 2) b`, with
the halting bound `kitQ₀ + kitQ₁ · |q|`. -/
noncomputable def handlerKit (secBits secBits' seedLen outLen : ℕ) :
    HandlerKit (params secBits seedLen outLen) (prgParams secBits' seedLen outLen) 17 where
  H b _ := Routine.ofXProg (Handler.handlerP (Handler.guard outLen) b) (fun _ => 0)
  q₀ := Handler.kitQ₀ secBits' seedLen outLen
  q₁ := Handler.kitQ₁ outLen
  runs b o q st hs := Handler.runsIn_handler secBits secBits' seedLen outLen b o q st hs

end StreamCipher

end Foundations
