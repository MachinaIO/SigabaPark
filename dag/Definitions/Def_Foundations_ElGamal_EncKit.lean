import Definitions.Def_Foundations_ElGamal_Machines
import Definitions.Def_Foundations_ElGamal_Reduction
import Definitions.Def_Foundations_MachineRoutine
import SigabaNeoStd.Machines.Prog.Lookup

/-!
# The handler kit of the closed ElGamal challenger (`EncHandlerKit`)

Boneh–Shoup (v0.6), proof of Theorem 11.5 (p. 448–451). The DDH and KDF wrappers of
`Def_Foundations_ElGamal_Reduction` inline the closed challenger `encOracle b` into the
semantic-security adversary. This file builds its handler routines and closes
`Foundations.ElGamalR.encHandlerKit_exists`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalE

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.ElGamalM

/-! ### The local programs (23 local tapes)

`0` answer, `1` state, `2` the query prefix `C`, `3` the cipher's input `I`, `4` its output `W`,
`5` the flag `F`, `6` `a`, `7` `v`, `8` `k`, `9` `M₀`, `10` `M₁`, `11` `X`, `12` `R`, `13` `G`,
`14` `D`, `15` `T`, `16`, `17` zeroed words, `18`, `19` lookup scratch, `20` membership,
`21` three components, `22` equal lengths. -/

/-- Clear the listed tapes. -/
def clrs : List (Fin 23) → Prog 23
  | [] => Prog.nop 0
  | j :: js => .seq (.prim (.clear j)) (clrs js)

theorem run_clrs : ∀ (js : List (Fin 23)) (s : Store 23),
    Prog.run (clrs js) s = fun t => if t ∈ js then [] else s t
  | [], s => by funext t; simp [clrs]
  | j :: js, s => by
    funext t
    simp only [clrs, run_seq, run_clear, run_clrs js, List.mem_cons, Function.update_apply]
    by_cases h1 : t = j <;> by_cases h2 : t ∈ js <;> simp [h1, h2]

theorem lf_clrs : ∀ js, (clrs js).LoopFree
  | [] => trivial
  | _ :: js => ⟨trivial, lf_clrs js⟩

theorem cf_clrs : ∀ js, (clrs js).CoinFree
  | [] => rfl
  | j :: js => by
    have := cf_clrs js
    simp only [Prog.CoinFree, clrs, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨trivial, this⟩

theorem pcount_clrs : ∀ js, pcount (clrs js) = js.length + 1
  | [] => rfl
  | _ :: js => by simp [clrs, pcount, pcount_clrs js]; ring

/-- The state stage: `a`, and (for a state with three components) `v`, `k`, the flag `21`. -/
def stS (n : ℕ) : Prog 23 :=
  .seq (.prim (.copy 11 1)) <| .seq (rdN 6 11 14 n) <|
    .ifBlank 11 (Prog.nop 21)
      (.seq (.prim (.snoc 21 true)) (.seq (rdN 7 11 14 n) (rdN 8 11 14 n)))

theorem run_stS_none (n : ℕ) (s : Store 23) (a : List Bool) (h1 : s 1 = MultiTapeTM.frame a)
    (h6 : s 6 = []) (h14 : s 14 = []) (ha : a.length < n) :
    Prog.run (stS n) s = Function.update (Function.update s 11 []) 6 a := by
  simp only [stS, run_seq, run_copy]
  rw [run_rdN (o := 6) (x := 11) (d := 14) (by decide) (by decide) (by decide) a []
    n _ (by simp [h1]) (by simp [h14]) ha]
  rw [run_ifBlank, if_pos (by simp), run_nop]
  funext t
  by_cases h6' : t = 6
  · subst h6'; simp [h6]
  · by_cases h11 : t = 11
    · subst h11; simp
    · simp [Function.update_apply, h6', h11]

theorem run_stS_some (n : ℕ) (s : Store 23) (a v k : List Bool)
    (h1 : s 1 = encodeTuple [a, v, k]) (h6 : s 6 = []) (h7 : s 7 = []) (h8 : s 8 = [])
    (h14 : s 14 = []) (h21 : s 21 = []) (ha : a.length < n) (hv : v.length < n)
    (hk : k.length < n) :
    Prog.run (stS n) s = Function.update (Function.update (Function.update (Function.update
      (Function.update s 11 []) 6 a) 7 v) 8 k) 21 [true] := by
  have hst : s 1 = MultiTapeTM.frame a ++ (MultiTapeTM.frame v ++ MultiTapeTM.frame k) := by
    rw [h1, Prog.encodeTuple_cons, Prog.encodeTuple_cons, Prog.encodeTuple_single]
  simp only [stS, run_seq, run_copy]
  rw [run_rdN (o := 6) (x := 11) (d := 14) (by decide) (by decide) (by decide) a
    (MultiTapeTM.frame v ++ MultiTapeTM.frame k) n _ (by simp [hst]) (by simp [h14]) ha]
  rw [run_ifBlank, if_neg (by simp [MultiTapeTM.frame])]
  simp only [run_seq, run_prim, Prim.apply]
  rw [run_rdN (o := 7) (x := 11) (d := 14) (by decide) (by decide) (by decide) v
    (MultiTapeTM.frame k) n _ (by simp) (by simp [h14]) hv]
  rw [run_rdN (o := 8) (x := 11) (d := 14) (by decide) (by decide) (by decide) k []
    n _ (by simp) (by simp [h14]) hk]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

/-! ### Reading a frame from an arbitrary word -/

theorem rdN_shape {k : ℕ} {o x d : Fin k} (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) (n : ℕ)
    (s : Store k) : ∃ e g : List Bool, e.length ≤ n ∧
      Prog.run (rdN o x d n) s =
        Function.update (Function.update (Function.update s o (s o ++ e)) x g) d [] := by
  obtain ⟨e, he, hl⟩ := rdLoop_append (x := x) (d := d) hox hod n s
  refine ⟨e, Prog.run (rdLoop o x d n) s x, hl, ?_⟩
  simp only [rdN, run_seq, run_clear]
  funext t
  simp only [Function.update_apply]
  split_ifs with htd htx hto
  · rfl
  · subst htx; rfl
  · subst hto; exact he
  · exact run_of_preserves _ (lf_rdLoop _ _ _ n) (rdLoop_preserves hto htx htd n) s

/-- The query stage: parse two frames `x₀, x₁` from (a copy of) `C`, compare `C` with
`frame x₀ ++ frame x₁` (flag `13`), the lengths (flag `22`) and look up `|x₀|` (flag `20`). -/
def stQ (n : ℕ) (tbl : List (List Bool × List Bool)) : Prog 23 :=
  .seq (.prim (.copy 15 2)) <| .seq (rdN 9 15 14 n) <| .seq (rdN 10 15 14 n) <|
  .seq (.prim (.copy 15 9)) <| .seq (frmN 12 15 n) <| .seq (.prim (.copy 15 10)) <|
  .seq (frmN 12 15 n) <| .seq (.prim (.eq 2 12 13)) <| .seq (.prim (.copy 16 9)) <|
  .seq (setZero 16) <| .seq (.prim (.copy 17 10)) <| .seq (setZero 17) <|
  .seq (.prim (.eq 16 17 22)) (lookupP 16 18 19 20 tbl [])

/-- The result of the query stage. -/
def outQ (tbl : List (List Bool × List Bool)) (s : Store 23) (x₀ x₁ : List Bool) : Store 23 :=
  let s₁ := Function.update (Function.update (Function.update (Function.update s 9 x₀) 10 x₁)
    14 []) 15 []
  let s₂ := Function.update (Function.update s₁ 12 (MultiTapeTM.frame x₀ ++ MultiTapeTM.frame x₁))
    13 [decide (s 2 = MultiTapeTM.frame x₀ ++ MultiTapeTM.frame x₁)]
  let s₃ := Function.update (Function.update (Function.update s₂ 16
    (List.replicate x₀.length false)) 17 (List.replicate x₁.length false)) 22
      [decide (x₀.length = x₁.length)]
  Function.update (Function.update (Function.update s₃ 20
    (lookupV tbl [] (List.replicate x₀.length false))) 18 []) 19 []

theorem run_stQ (n : ℕ) (tbl : List (List Bool × List Bool)) (s : Store 23) (h9 : s 9 = [])
    (h10 : s 10 = []) (h12 : s 12 = []) (h14 : s 14 = []) :
    ∃ x₀ x₁ : List Bool, x₀.length ≤ n ∧ x₁.length ≤ n ∧
      (∀ m₀ m₁ : List Bool, s 2 = MultiTapeTM.frame m₀ ++ MultiTapeTM.frame m₁ →
        m₀.length < n → m₁.length < n → x₀ = m₀ ∧ x₁ = m₁) ∧
      Prog.run (stQ n tbl) s = outQ tbl s x₀ x₁ := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = Function.update s 15 (s 2) := ⟨_, rfl⟩
  obtain ⟨e₀, g₀, he₀, hr₀⟩ := rdN_shape (o := (9 : Fin 23)) (x := 15) (d := 14) (by decide)
    (by decide) (by decide) n s1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = Prog.run (rdN 9 15 14 n) s1 := ⟨_, rfl⟩
  obtain ⟨e₁, g₁, he₁, hr₁⟩ := rdN_shape (o := (10 : Fin 23)) (x := 15) (d := 14) (by decide)
    (by decide) (by decide) n s2
  have e9 : s2 9 = e₀ := by rw [hs2, hr₀]; simp [hs1, h9]
  have e10 : s2 10 = [] := by rw [hs2, hr₀]; simp [hs1, h10]
  refine ⟨e₀, e₁, he₀, he₁, fun m₀ m₁ hC hm₀ hm₁ => ?_, ?_⟩
  · have hx := run_rdN (o := (9 : Fin 23)) (x := 15) (d := 14) (by decide) (by decide)
      (by decide) m₀ (MultiTapeTM.frame m₁) n s1 (by simp [hs1, hC]) (by simp [hs1, h14]) hm₀
    have h0 : e₀ = m₀ := by
      have := congrArg (fun t => t 9) hx
      rw [← hs2] at this
      simpa [e9, hs1, h9] using this
    have g15 : s2 15 = MultiTapeTM.frame m₁ := by rw [hs2, hx]; simp
    have hy := run_rdN (o := (10 : Fin 23)) (x := 15) (d := 14) (by decide) (by decide)
      (by decide) m₁ [] n s2 (by simp [g15]) (by rw [hs2, hr₀]; simp) hm₁
    refine ⟨h0, ?_⟩
    have := congrArg (fun t => t 10) hy
    rw [hr₁] at this
    simpa [e10] using this
  · simp only [stQ, run_seq, run_copy]
    rw [← hs1, ← hs2, hr₁]
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = Function.update (Function.update (Function.update s2 10
      (s2 10 ++ e₁)) 15 g₁) 14 [] := ⟨_, rfl⟩
    rw [← hs3]
    have e3_9 : s3 9 = e₀ := by simp [hs3, e9]
    have e3_10 : s3 10 = e₁ := by simp [hs3, e10]
    rw [run_frmN (o := (12 : Fin 23)) (a := 15) (by decide) n (Function.update s3 15 (s3 9))
      (by simp [e3_9, he₀])]
    rw [run_frmN (o := (12 : Fin 23)) (a := 15) (by decide) n _ (by simp [e3_10, he₁])]
    simp only [run_prim, Prim.apply, run_setZero]
    rw [run_lookupP (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hs2' : ∀ t, t ≠ 9 → t ≠ 15 → t ≠ 14 → s2 t = s t := by
      intro t h9' h15 h14'
      rw [hs2, hr₀]
      simp [Function.update_apply, h9', h15, h14', hs1]
    funext t
    unfold outQ
    simp only [Function.update_apply]
    by_cases ht : t = 9 ∨ t = 10 ∨ t = 14 ∨ t = 15 ∨ t = 12 ∨ t = 13 ∨ t = 16 ∨ t = 17 ∨
      t = 22 ∨ t = 20 ∨ t = 18 ∨ t = 19
    · rcases ht with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp [hs3, e9, e10, e3_9, e3_10, hs2' 2 (by decide) (by decide) (by decide), h12,
          hs2' 12 (by decide) (by decide) (by decide), List.replicate_inj]
    · push_neg at ht
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9', h10', h11, h12'⟩ := ht
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9', h10', h11, h12', hs3, hs2' t h1 h4 h3]

/-! ### The flag, the cipher's input, and the program before the cipher -/

/-- The flag stage: `5 := [true]` iff three components, `C` a pair, equal lengths, a message. -/
def stF : Prog 23 :=
  .ifBlank 21 (Prog.nop 5) (.ifBit 13 (.ifBit 22 (.ifBlank 20 (Prog.nop 5)
    (.prim (.snoc 5 true))) (Prog.nop 5)) (Prog.nop 5))

theorem run_stF (s : Store 23) (h5 : s 5 = []) :
    Prog.run stF s = Function.update s 5 (if s 21 ≠ [] ∧ hd (s 13) = true ∧
      hd (s 22) = true ∧ s 20 ≠ [] then [true] else []) := by
  simp only [stF, run_ifBlank, run_ifBit]
  split_ifs <;> simp_all [Prim.apply, run_prim]

/-- The tape of `m_b`. -/
def mb (b : Bool) : Fin 23 := if b then 10 else 9

/-- The input stage: if the flag is up, `3 := pw ++ frame k ++ frame m_b`. -/
def stI (b : Bool) (n : ℕ) (pw : List Bool) : Prog 23 :=
  .ifBlank 5 (Prog.nop 3) <| .seq (putW 3 pw) <| .seq (.prim (.copy 15 8)) <|
    .seq (frmN 3 15 n) <| .seq (.prim (.copy 15 (mb b))) (frmN 3 15 n)

theorem run_stI_off (b : Bool) (n : ℕ) (pw : List Bool) (s : Store 23) (h5 : s 5 = []) :
    Prog.run (stI b n pw) s = s := by
  simp [stI, run_ifBlank, h5]

theorem run_stI_on (b : Bool) (n : ℕ) (pw : List Bool) (s : Store 23) (h5 : s 5 ≠ [])
    (h8 : (s 8).length ≤ n) (hb : (s (mb b)).length ≤ n) :
    Prog.run (stI b n pw) s = Function.update (Function.update s 3
      (pw ++ MultiTapeTM.frame (s 8) ++ MultiTapeTM.frame (s (mb b)))) 15 [] := by
  have hmb3 : mb b ≠ 3 := by cases b <;> decide
  have hmb15 : mb b ≠ 15 := by cases b <;> decide
  simp only [stI, run_ifBlank, if_neg h5, run_seq, run_putW, run_copy]
  rw [run_frmN (o := (3 : Fin 23)) (a := 15) (by decide) n
    (Function.update (Function.update s 3 pw) 15 (Function.update s 3 pw 8)) (by simpa using h8)]
  rw [run_frmN (o := (3 : Fin 23)) (a := 15) (by decide) n _ (by simpa [hmb3, hmb15] using hb)]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all [hmb3, hmb15]

/-- The garbage tapes of the program before the cipher. -/
def garbA : List (Fin 23) := [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

/-- **The program before the cipher.** -/
def progA (b : Bool) (n : ℕ) (tbl : List (List Bool × List Bool)) (pw : List Bool) : Prog 23 :=
  .seq (stS n) <| .seq (stQ n tbl) <| .seq stF <| .seq (stI b n pw) (clrs garbA)

/-- The local input store: the state on `1`, the query prefix on `2`. -/
def sIn (st C : List Bool) : Store 23 := fun t => if t = 1 then st else if t = 2 then C else []

/-- The membership table of the message lengths. -/
noncomputable def tblL (lens : Finset ℕ) : List (List Bool × List Bool) :=
  lens.toList.map fun ℓ => (List.replicate ℓ false, [true])

theorem lookupV_tblL (lens : Finset ℕ) (ℓ : ℕ) :
    lookupV (tblL lens) [] (List.replicate ℓ false) = if ℓ ∈ lens then [true] else [] := by
  unfold tblL
  rw [lookupV_const (fun ℓ => List.replicate ℓ false) [true] [] _ lens.toList]
  simp [List.replicate_inj]

/-- The local store after the program, valid case. -/
def outAv (st I a v : List Bool) : Store 23 := fun t =>
  if t = 1 then st else if t = 3 then I else if t = 5 then [true] else if t = 6 then a
  else if t = 7 then v else []

/-- The local store after the program, invalid case. -/
def outAi (st A V : List Bool) : Store 23 := fun t =>
  if t = 1 then st else if t = 6 then A else if t = 7 then V else []

theorem frame_ne_nil (u : List Bool) : MultiTapeTM.frame u ≠ [] := by
  simp [MultiTapeTM.frame]

theorem run_progA_valid (lens : Finset ℕ) (b : Bool) (n : ℕ) (pw a v k m₀ m₁ : List Bool)
    (ha : a.length < n) (hv : v.length < n) (hk : k.length < n) (hm₀ : m₀.length < n)
    (hm₁ : m₁.length < n) (hl : m₀.length ∈ lens) (he : m₀.length = m₁.length) :
    Prog.run (progA b n (tblL lens) pw)
        (sIn (encodeTuple [a, v, k]) (MultiTapeTM.frame m₀ ++ MultiTapeTM.frame m₁)) =
      outAv (encodeTuple [a, v, k])
        (pw ++ MultiTapeTM.frame k ++ MultiTapeTM.frame (if b then m₁ else m₀)) a v := by
  set s := sIn (encodeTuple [a, v, k]) (MultiTapeTM.frame m₀ ++ MultiTapeTM.frame m₁)
  simp only [progA, run_seq]
  rw [run_stS_some n s a v k (by simp [s, sIn]) (by simp [s, sIn]) (by simp [s, sIn])
    (by simp [s, sIn]) (by simp [s, sIn]) (by simp [s, sIn]) ha hv hk]
  obtain ⟨x₀, x₁, -, -, hx, hq⟩ := run_stQ n (tblL lens) (Function.update (Function.update
    (Function.update (Function.update (Function.update s 11 []) 6 a) 7 v) 8 k) 21 [true])
    (by simp [s, sIn]) (by simp [s, sIn]) (by simp [s, sIn]) (by simp [s, sIn])
  obtain ⟨rfl, rfl⟩ := hx m₀ m₁ (by simp [s, sIn]) hm₀ hm₁
  rw [hq, run_stF _ (by simp [outQ, s, sIn])]
  have hl' : x₁.length ∈ lens := he ▸ hl
  rw [if_pos (by simp [outQ, he, lookupV_tblL, hl, hl', s, sIn, hd])]
  rw [run_stI_on _ _ _ _ (by simp) (by simp [outQ]; omega)
    (by cases b <;> simp [outQ, mb] <;> omega)]
  rw [run_clrs]
  funext t
  fin_cases t <;> simp [outAv, outQ, garbA, mb, s, sIn] <;> cases b <;> simp

theorem run_progA_invalid (lens : Finset ℕ) (b : Bool) (n : ℕ) (pw a : List Bool)
    (x : Option (List Bool × List Bool)) (C : List Bool) (ha : a.length < n)
    (hx : ∀ v k, x = some (v, k) → v.length < n ∧ k.length < n)
    (hC : C.length < n)
    (hnv : ¬ ((∃ v k, x = some (v, k)) ∧ ∃ m₀ m₁, C = MultiTapeTM.frame m₀ ++ MultiTapeTM.frame m₁ ∧
      m₀.length ∈ lens ∧ m₀.length = m₁.length)) :
    ∃ V : List Bool, V.length < n ∧
      Prog.run (progA b n (tblL lens) pw) (sIn (ElGamalR.encSt (a, x)) C) =
        outAi (ElGamalR.encSt (a, x)) a V := by
  set s := sIn (ElGamalR.encSt (a, x)) C
  simp only [progA, run_seq]
  -- after the state stage
  obtain ⟨s1, hs1, h21⟩ : ∃ s1, Prog.run (stS n) s = s1 ∧
      (s1 21 ≠ [] → ∃ v k, x = some (v, k)) ∧ s1 9 = [] ∧ s1 10 = [] ∧ s1 12 = [] ∧
      s1 14 = [] ∧ s1 5 = [] ∧ s1 2 = C ∧ s1 1 = ElGamalR.encSt (a, x) ∧ s1 3 = [] ∧
      s1 4 = [] ∧ s1 0 = [] ∧ s1 6 = a ∧ (s1 7).length < n := by
    rcases x with _ | ⟨v, k⟩
    · refine ⟨_, run_stS_none n s a (by simp [s, sIn, ElGamalR.encSt, Prog.encodeTuple_single])
        (by simp [s, sIn]) (by simp [s, sIn]) ha, ?_⟩
      simp [s, sIn]; omega
    · obtain ⟨hv, hk⟩ := hx v k rfl
      refine ⟨_, run_stS_some n s a v k (by simp [s, sIn, ElGamalR.encSt]) (by simp [s, sIn])
        (by simp [s, sIn]) (by simp [s, sIn]) (by simp [s, sIn]) (by simp [s, sIn]) ha hv hk, ?_⟩
      simp [s, sIn, hv]
  obtain ⟨h3c, h9, h10, h12, h14, h5, h2, h1, h3, h4, h0, h6, h7⟩ := h21
  rw [hs1]
  obtain ⟨x₀, x₁, -, -, -, hq⟩ := run_stQ n (tblL lens) s1 h9 h10 h12 h14
  rw [hq, run_stF _ (by simp [outQ, h5])]
  rw [if_neg ?_]
  · rw [run_stI_off _ _ _ _ (by simp), run_clrs]
    refine ⟨s1 7, h7, ?_⟩
    funext t
    fin_cases t <;> simp [outAi, outQ, garbA, h0, h1, h3, h4, h6]
  · rintro ⟨hc21, hc13, hc22, hc20⟩
    apply hnv
    refine ⟨h3c (by simpa [outQ] using hc21), x₀, x₁, ?_, ?_, ?_⟩
    · simpa [outQ, h2] using hc13
    · simp only [outQ, Function.update_apply] at hc20
      simp only [lookupV_tblL] at hc20
      by_contra hm
      simp [hm] at hc20
    · simpa [outQ] using hc22

/-! ### The program after the cipher, and the program of the input channel -/

/-- The answer stage. -/
def stAns (n : ℕ) : Prog 23 :=
  .ifBlank 5 (Prog.nop 0) <| .seq (.prim (.clear 1)) <| .seq (.prim (.copy 15 6)) <|
    .seq (frmN 1 15 n) <| .seq (.prim (.copy 15 7)) <| .seq (frmN 0 15 n) <|
      .seq (.prim (.copy 15 9)) (frmN 0 15 n)

/-- All local tapes but the answer and the state. -/
def garbC : List (Fin 23) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
  21, 22]

/-- **The program after the cipher.** -/
def progC (n : ℕ) : Prog 23 :=
  .seq (dec1P 4 9 10 11 12 13 14 n) <| .seq (stAns n) (clrs garbC)

theorem dist7C : Dist7 (4 : Fin 23) 9 10 11 12 13 14 := by
  constructor <;> decide

theorem run_dec1P_other (n : ℕ) (s : Store 23) (j : Fin 23) (hj : j ∉ [9, 10, 11, 12, 13, 14]) :
    Prog.run (dec1P 4 9 10 11 12 13 14 n) s j = s j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨h9, h10, h11, h12, h13, h14⟩ := hj
  exact run_of_preserves _ (lf_dec1P _ _ _ _ _ _ _ n)
    (dec1P_preserves h9 h10 h11 h12 h13 h14 n) s

theorem run_frmN_other {k : ℕ} {o a j : Fin k} (hjo : j ≠ o) (hja : j ≠ a) (n : ℕ) (s : Store k) :
    Prog.run (frmN o a n) s j = s j :=
  run_of_preserves _ (lf_frmN o a n) (frmN_preserves hjo hja n) s

/-- The local store after the whole channel, valid case. -/
def outCv (ans st : List Bool) : Store 23 := fun t => if t = 0 then ans else if t = 1 then st else []

theorem run_progC_valid (n : ℕ) (st I a v w : List Bool) (hw : w.length ≤ n) (ha : a.length ≤ n)
    (hv : v.length ≤ n) :
    Prog.run (progC n) (Function.update (outAv st I a v) 4 w) =
      outCv (MultiTapeTM.frame v ++ MultiTapeTM.frame (StreamCipher.dec1 w))
        (MultiTapeTM.frame a) := by
  set s := Function.update (outAv st I a v) 4 w
  have h9 := run_dec1P dist7C n s (by simp [s, outAv]) (by simp [s, outAv]) (by simp [s, outAv])
    (by simpa [s] using hw)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = Prog.run (dec1P 4 9 10 11 12 13 14 n) s := ⟨_, rfl⟩
  have o : ∀ j, j ∉ [9, 10, 11, 12, 13, 14] → s1 j = s j := hs1 ▸ run_dec1P_other n s
  have h9' : s1 9 = StreamCipher.dec1 w := by rw [hs1, h9]; simp [s]
  have hdl : (StreamCipher.dec1 w).length ≤ n := (length_dec1_le w).trans hw
  have h5 : s1 5 = [true] := by rw [o 5 (by decide)]; simp [s, outAv]
  have h6 : s1 6 = a := by rw [o 6 (by decide)]; simp [s, outAv]
  have h7 : s1 7 = v := by rw [o 7 (by decide)]; simp [s, outAv]
  have h0 : s1 0 = [] := by rw [o 0 (by decide)]; simp [s, outAv]
  simp only [progC, run_seq]
  rw [← hs1]
  simp only [stAns, run_ifBlank, h5, run_seq, run_clear, run_copy]
  rw [if_neg (by simp)]
  rw [run_frmN (o := (0 : Fin 23)) (a := 15) (by decide) n _
    (by simp [run_frmN_other, h9', hdl])]
  rw [run_frmN (o := (0 : Fin 23)) (a := 15) (by decide) n _ (by simp [run_frmN_other, h7, hv])]
  rw [run_frmN (o := (1 : Fin 23)) (a := 15) (by decide) n _ (by simp [h6, ha])]
  rw [run_clrs]
  funext t
  fin_cases t <;> simp [outCv, garbC, h0, h6, h7, h9']

theorem run_progC_invalid (n : ℕ) (st A V w : List Bool) (hw : w.length ≤ n) :
    Prog.run (progC n) (Function.update (outAi st A V) 4 w) = outCv [] st := by
  set s := Function.update (outAi st A V) 4 w
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = Prog.run (dec1P 4 9 10 11 12 13 14 n) s := ⟨_, rfl⟩
  have o : ∀ j, j ∉ [9, 10, 11, 12, 13, 14] → s1 j = s j := hs1 ▸ run_dec1P_other n s
  have h5 : s1 5 = [] := by rw [o 5 (by decide)]; simp [s, outAi]
  have h0 : s1 0 = [] := by rw [o 0 (by decide)]; simp [s, outAi]
  have h1 : s1 1 = st := by rw [o 1 (by decide)]; simp [s, outAi]
  simp only [progC, run_seq]
  rw [← hs1]
  simp only [stAns, run_ifBlank, h5, if_true, run_nop, run_clrs]
  funext t
  fin_cases t <;> simp [outCv, garbC, h0, h1]

/-- **The program of the input channel**: answer the first component of the state. -/
def prog1 (n : ℕ) : Prog 23 :=
  .seq (.prim (.copy 11 1)) <| .seq (rdN 0 11 14 n) (.prim (.clear 11))

theorem run_prog1 (n : ℕ) (a : List Bool) (x : Option (List Bool × List Bool))
    (ha : a.length < n) :
    Prog.run (prog1 n) (sIn (ElGamalR.encSt (a, x)) []) = outCv a (ElGamalR.encSt (a, x)) := by
  obtain ⟨r, hr⟩ : ∃ r, ElGamalR.encSt (a, x) = MultiTapeTM.frame a ++ r := by
    rcases x with _ | ⟨v, k⟩
    · exact ⟨[], by simp [ElGamalR.encSt, Prog.encodeTuple_single]⟩
    · exact ⟨encodeTuple [v, k], by simp [ElGamalR.encSt, Prog.encodeTuple_cons]⟩
  simp only [prog1, run_seq, run_copy, run_clear]
  rw [run_rdN (o := (0 : Fin 23)) (x := 11) (d := 14) (by decide) (by decide) (by decide) a r n _
    (by simp [sIn, hr]) (by simp [sIn]) ha]
  funext t
  fin_cases t <;> simp [outCv, sIn]

/-! ### Structure of the local programs -/

theorem cfB_rdN {k : ℕ} (o x d : Fin k) (n : ℕ) : (rdN o x d n).coinFreeB = true := cf_rdN o x d n
theorem cfB_frmN {k : ℕ} (o a : Fin k) (n : ℕ) : (frmN o a n).coinFreeB = true := cf_frmN o a n
theorem cfB_dec1P {k : ℕ} (a o c₁ c₂ f g d : Fin k) (n : ℕ) :
    (dec1P a o c₁ c₂ f g d n).coinFreeB = true := cf_dec1P a o c₁ c₂ f g d n
theorem cfB_putW {k : ℕ} (o : Fin k) (w : List Bool) : (putW o w).coinFreeB = true :=
  coinFree_putW o w
theorem cfB_lookupP {k : ℕ} (d sc f o : Fin k) (tbl : List (List Bool × List Bool))
    (dv : List Bool) : (lookupP d sc f o tbl dv).coinFreeB = true := coinFree_lookupP tbl dv
theorem cfB_clrs (js : List (Fin 23)) : (clrs js).coinFreeB = true := cf_clrs js

theorem lf_progA (b : Bool) (n : ℕ) (tbl : List (List Bool × List Bool)) (pw : List Bool) :
    (progA b n tbl pw).LoopFree := by
  simp [progA, stS, stQ, stF, stI, Prog.LoopFree, Prog.nop, setZero, lf_rdN, lf_frmN,
    loopFree_putW, loopFree_lookupP, lf_clrs]

theorem cf_progA (b : Bool) (n : ℕ) (tbl : List (List Bool × List Bool)) (pw : List Bool) :
    (progA b n tbl pw).CoinFree := by
  simp [Prog.CoinFree, progA, stS, stQ, stF, stI, Prog.coinFreeB, Prog.nop, setZero, cfB_rdN,
    cfB_frmN, cfB_putW, cfB_lookupP, cfB_clrs]

theorem lf_progC (n : ℕ) : (progC n).LoopFree := by
  simp [progC, stAns, Prog.LoopFree, Prog.nop, lf_frmN, lf_dec1P, lf_clrs]

theorem cf_progC (n : ℕ) : (progC n).CoinFree := by
  simp [Prog.CoinFree, progC, stAns, Prog.coinFreeB, Prog.nop, cfB_frmN, cfB_dec1P, cfB_clrs]

theorem lf_prog1 (n : ℕ) : (prog1 n).LoopFree := by
  simp [prog1, Prog.LoopFree, lf_rdN]

theorem cf_prog1 (n : ℕ) : (prog1 n).CoinFree := by
  simp [Prog.CoinFree, prog1, Prog.coinFreeB, cfB_rdN]

theorem pcount_progA (b : Bool) (n : ℕ) (tbl : List (List Bool × List Bool)) (pw : List Bool) :
    pcount (progA b n tbl pw) = 60 * n + pw.length + lookCount tbl [] + 64 := by
  simp [progA, stS, stQ, stF, stI, pcount, Prog.nop, setZero, pcount_rdN, pcount_frmN,
    pcount_putW, pcount_lookupP, pcount_clrs, garbA]
  ring

theorem pcount_progC (n : ℕ) : pcount (progC n) = 28 * n + 43 := by
  simp [progC, stAns, pcount, Prog.nop, pcount_frmN, pcount_dec1P, pcount_clrs, garbC]
  ring

theorem pcount_prog1 (n : ℕ) : pcount (prog1 n) = 8 * n + 4 := by
  simp [prog1, pcount, pcount_rdN]
  ring

/-- A loop-free program has at most `60` states per primitive. -/
theorem size_le_pcount {k : ℕ} : ∀ p : Prog k, p.LoopFree → p.size ≤ 60 * pcount p
  | .prim a, _ => by cases a <;> simp [Prog.size, pcount, Prim.pad]
  | .coin _, _ => by simp [Prog.size, pcount]
  | .seq p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, pcount]; omega
  | .ifBlank _ p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, pcount]; omega
  | .ifBit _ p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, pcount]; omega
  | .loop _ _, h => h.elim

end Foundations.ElGamalE
