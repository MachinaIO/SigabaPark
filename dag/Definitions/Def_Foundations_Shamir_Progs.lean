import Definitions.Def_Foundations_Shamir_Field
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.Lookup


/-!
# Loop-free tape programs for Shamir's secret sharing

The tape programs of the machines of `Def_Foundations_Impl_Shamir`, each with its pure semantics
(`Prog.run`). Every program here is **loop-free and coin-free**, written over any tapes of a
machine with `n` tapes (the tapes are arguments), and unrolled at the meta level over the fixed
parameters (the number of bits `k`, the number of shares `N`, the constants). So its run is proved
by induction on the unrolling, and its time is read off its number of primitives
(`Prog.timeBoundT_le_pcount`). Each run lemma says what the program writes on its output tapes
and that it leaves every tape outside a short list alone (`Keeps`); the scratch tapes of the list
are left with unspecified contents.

* `cxP S W F K cs`: `S := cxorW S W cs` (for every bit of `W`, popped from the front, XOR the next
  constant word into `S` if it is set). `|cs| (|c| + 5) + 1` primitives (`pcount_cxP`).
* `emitP O S F m`: `O := O ++ frame S` for `|S| = m` (`3 m + 2` primitives).
* `readFrameP Y V F m`: for `Y = frame u ++ r` with `|u| = m`: `Y := r`, `V := V ++ u`.
* `readElemP Jw H G N`: for `Jw = frame (unary j) ++ r` with `j ≤ N`: `Jw := r`, `H := unary j`;
  for `Jw = []`: `H := []`.
* `memP Jw H C F M G N`: from `Jw = encodeTuple [unary j | j ∈ L]` (`L` strictly increasing, in
  `1 … N`), `M := [decide (i ∈ L) | i = 1 … N]` (`run_memP`, with the invariant `MemInv`).
* `innerP` (the product loop of the combiner): multiply `V` by the constant `cst j i` for every
  index `i ≠ j` whose membership bit is set (`run_innerP`, semantics `innerSem`).
* `outerP` (the sum loop of the combiner): for every member `j`, read the next share, run the
  product loop and XOR the result into `ACC` (`run_outerP`, semantics `outerSem`).
* `shareLoop` (the shares): for every index `i`, `O := O ++ frame (cxorW A R (cst i))`
  (`run_shareLoop`).
* `coinsLF r b m`: append `m` fair coins to `r` (`law_coinsLF`).
* Structure: `cf_*` (coin-free), `lf_*` (loop-free), `pcount_*` (number of primitives, exact or
  bounded), `size_le_of_loopFree` (at most `60` states per primitive).
-/

set_option linter.unusedSimpArgs false

namespace Foundations

namespace Shamir

open SigabaNeo SigabaNeo.Tape Cslib Turing

variable {n : ℕ}

/-- `s'` agrees with `s` outside the tapes `T`. -/
def Keeps (T : List (Fin n)) (s s' : Store n) : Prop := ∀ t, t ∉ T → s' t = s t

theorem Keeps.refl (T : List (Fin n)) (s : Store n) : Keeps T s s := fun _ _ => rfl

theorem Keeps.trans {T : List (Fin n)} {s s' s'' : Store n} (h : Keeps T s s') (h' : Keeps T s' s'') :
    Keeps T s s'' := fun t ht => (h' t ht).trans (h t ht)

theorem Keeps.mono {T T' : List (Fin n)} {s s' : Store n} (h : Keeps T s s') (hT : ∀ t ∈ T, t ∈ T') :
    Keeps T' s s' := fun t ht => h t fun h' => ht (hT t h')

theorem keeps_update {T : List (Fin n)} {s : Store n} {i : Fin n} (hi : i ∈ T) (w : List Bool) :
    Keeps T s (Function.update s i w) := fun t ht => by
  rw [Function.update_of_ne]; rintro rfl; exact ht hi

/-! ### A no-op -/

/-- A no-op: `i := i`. -/
def skipP (i : Fin n) : Prog n := .prim (.copy i i)

@[simp] theorem run_skipP (i : Fin n) (s : Store n) : Prog.run (skipP i) s = s := by
  simp [skipP, Prog.run_prim, Prim.apply]

/-! ### Conditional XOR of constants -/

/-- One round of `cxP`: pop a bit of `W` into `F`; if it is set, `S := S ⊕ c` (`c` written on `K`). -/
def cxStep (S W F K : Fin n) (c : List Bool) : Prog n :=
  .seq (.prim (.pop W F)) (.ifBit F (.seq (Prog.putW K c) (.prim (.carry OTP.xorOp S K))) (skipP K))

/-- **Conditional XOR of constants**: for each constant `c` of `cs` and the next bit of `W`, XOR `c`
into `S` if the bit is set. -/
def cxP (S W F K : Fin n) : List (List Bool) → Prog n
  | [] => skipP K
  | c :: cs => .seq (cxStep S W F K c) (cxP S W F K cs)

section Distinct4

variable {S W F K : Fin n} (hSW : S ≠ W) (hSF : S ≠ F) (hSK : S ≠ K) (hWF : W ≠ F) (hWK : W ≠ K)
include hSW hSF hSK hWF hWK

theorem run_cxStep (c : List Bool) (s : Store n) :
    Prog.run (cxStep S W F K c) s S = (if (s W).headD false then OTP.xorWord (s S) c else s S) ∧
    Prog.run (cxStep S W F K c) s W = (s W).tail ∧
    Keeps [S, W, F, K] s (Prog.run (cxStep S W F K c) s) := by
  have hd1 : Tape.hd ((s W).take 1) = (s W).headD false := by
    cases s W <;> rfl
  simp only [cxStep, Prog.run_seq, Prog.run_prim, Prim.apply, Prog.run_ifBit]
  rw [Function.update_self, hd1]
  split_ifs with h
  · simp only [Prog.run_putW, Prim.apply]
    refine ⟨?_, ?_, ?_⟩
    · simp [Function.update_apply, hSW, hSF, hSK, OTP.xorWord]
    · simp [Function.update_apply, hSW.symm, hWF, hWK]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [Function.update_apply, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  · simp only [run_skipP]
    refine ⟨?_, ?_, ?_⟩
    · simp [Function.update_apply, hSW, hSF]
    · simp [Function.update_apply, hWF]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [Function.update_apply, ht.1, ht.2.1, ht.2.2.1]

/-- **The run of `cxP`**: `S := cxorW S W cs`, `W := W.drop |cs|`, tapes outside `S W F K` kept. -/
theorem run_cxP (cs : List (List Bool)) (s : Store n) :
    Prog.run (cxP S W F K cs) s S = cxorW (s S) (s W) cs ∧
    Prog.run (cxP S W F K cs) s W = (s W).drop cs.length ∧
    Keeps [S, W, F, K] s (Prog.run (cxP S W F K cs) s) := by
  induction cs generalizing s with
  | nil => simp [cxP, Keeps.refl]
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := run_cxStep hSW hSF hSK hWF hWK c s
    obtain ⟨i1, i2, i3⟩ := ih (Prog.run (cxStep S W F K c) s)
    simp only [cxP, Prog.run_seq]
    refine ⟨?_, ?_, h3.trans i3⟩
    · rw [i1, h1, h2]
      cases hw : s W with
      | nil => simp
      | cons x w => cases x <;> simp
    · rw [i2, h2, List.length_cons, ← List.drop_one, List.drop_drop]
      congr 1
      omega

end Distinct4

/-! ### Emitting a frame -/

/-- `m` rounds of: append `1`, pop a bit of `S` into `F`, append it. -/
def emitBits (O S F : Fin n) : ℕ → Prog n
  | 0 => skipP O
  | m + 1 => .seq (.seq (.prim (.snoc O true)) (.seq (.prim (.pop S F)) (.prim (.snocHead O F))))
      (emitBits O S F m)

/-- **Emit a frame**: `O := O ++ frame S` for `|S| = m`. -/
def emitP (O S F : Fin n) (m : ℕ) : Prog n := .seq (emitBits O S F m) (.prim (.snoc O false))

section Distinct3

variable {O S F : Fin n} (hOS : O ≠ S) (hOF : O ≠ F) (hSF : S ≠ F)
include hOS hOF hSF

theorem run_emitBits (m : ℕ) (s : Store n) (hm : (s S).length = m) :
    Prog.run (emitBits O S F m) s O = s O ++ (s S).flatMap (fun b => [true, b]) ∧
    Prog.run (emitBits O S F m) s S = [] ∧
    Keeps [O, S, F] s (Prog.run (emitBits O S F m) s) := by
  induction m generalizing s with
  | zero =>
    rw [List.length_eq_zero_iff] at hm
    simp [emitBits, hm, Keeps.refl]
  | succ m ih =>
    obtain ⟨x, w, hxw⟩ : ∃ x w, s S = x :: w := by
      cases h : s S with
      | nil => rw [h] at hm; simp at hm
      | cons x w => exact ⟨x, w, rfl⟩
    set s1 := Prog.run (.seq (.prim (.snoc O true)) (.seq (.prim (.pop S F)) (.prim (.snocHead O F)))) s
      with hs1
    have e1 : s1 O = s O ++ [true, x] := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hOS, hOF, hSF, hOS.symm, hOF.symm, hSF.symm, hxw]
    have e2 : s1 S = w := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hOS, hOF, hSF, hOS.symm, hOF.symm, hSF.symm, hxw]
    have e3 : Keeps [O, S, F] s s1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, ht.1, ht.2.1, ht.2.2]
    obtain ⟨i1, i2, i3⟩ := ih s1 (by rw [e2]; rw [hxw] at hm; simpa using hm)
    rw [emitBits, Prog.run_seq, ← hs1]
    refine ⟨?_, i2, e3.trans i3⟩
    rw [i1, e1, e2, hxw]
    simp

/-- **The run of `emitP`**: `O := O ++ frame S`, `S := []`. -/
theorem run_emitP (m : ℕ) (s : Store n) (hm : (s S).length = m) :
    Prog.run (emitP O S F m) s O = s O ++ MultiTapeTM.frame (s S) ∧
    Prog.run (emitP O S F m) s S = [] ∧
    Keeps [O, S, F] s (Prog.run (emitP O S F m) s) := by
  obtain ⟨i1, i2, i3⟩ := run_emitBits hOS hOF hSF m s hm
  simp only [emitP, Prog.run_seq, Prog.run_prim, Prim.apply]
  refine ⟨?_, ?_, i3.trans (keeps_update (by simp) _)⟩
  · rw [Function.update_self, i1, MultiTapeTM.frame]; simp
  · rw [Function.update_of_ne hOS.symm, i2]

end Distinct3

/-! ### Reading a frame of known length -/

/-- `m` rounds of: drop the `1` of `Y`, pop a bit of `Y` into `F`, append it to `V`. -/
def readBits (Y V F : Fin n) : ℕ → Prog n
  | 0 => skipP Y
  | m + 1 => .seq (.seq (.prim (.tail Y)) (.seq (.prim (.pop Y F)) (.prim (.snocHead V F))))
      (readBits Y V F m)

/-- **Read a frame of `m` bits** from the front of `Y` and append its word to `V`. -/
def readFrameP (Y V F : Fin n) (m : ℕ) : Prog n := .seq (readBits Y V F m) (.prim (.tail Y))

section Distinct3'

variable {Y V F : Fin n} (hYV : Y ≠ V) (hYF : Y ≠ F) (hVF : V ≠ F)
include hYV hYF hVF

theorem run_readBits (u r : List Bool) (s : Store n) (hY : s Y = u.flatMap (fun b => [true, b]) ++ r) :
    Prog.run (readBits Y V F u.length) s Y = r ∧
    Prog.run (readBits Y V F u.length) s V = s V ++ u ∧
    Keeps [Y, V, F] s (Prog.run (readBits Y V F u.length) s) := by
  induction u generalizing s with
  | nil => simp [readBits, hY, Keeps.refl]
  | cons x u ih =>
    set s1 := Prog.run (.seq (.prim (.tail Y)) (.seq (.prim (.pop Y F)) (.prim (.snocHead V F)))) s
      with hs1
    have hY' : s Y = true :: x :: (u.flatMap (fun b => [true, b]) ++ r) := by rw [hY]; simp
    have e1 : s1 Y = u.flatMap (fun b => [true, b]) ++ r := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hYV, hYF, hVF, hYV.symm, hYF.symm, hVF.symm, hY']
    have e2 : s1 V = s V ++ [x] := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hYV, hYF, hVF, hYV.symm, hYF.symm, hVF.symm, hY']
    have e3 : Keeps [Y, V, F] s s1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, ht.1, ht.2.1, ht.2.2]
    obtain ⟨i1, i2, i3⟩ := ih s1 e1
    rw [List.length_cons, readBits, Prog.run_seq, ← hs1]
    refine ⟨i1, ?_, e3.trans i3⟩
    rw [i2, e2]; simp

/-- **The run of `readFrameP`**: for `Y = frame u ++ r`, `Y := r` and `V := V ++ u`. -/
theorem run_readFrameP (u r : List Bool) (s : Store n) (hY : s Y = MultiTapeTM.frame u ++ r) :
    Prog.run (readFrameP Y V F u.length) s Y = r ∧
    Prog.run (readFrameP Y V F u.length) s V = s V ++ u ∧
    Keeps [Y, V, F] s (Prog.run (readFrameP Y V F u.length) s) := by
  obtain ⟨i1, i2, i3⟩ := run_readBits hYV hYF hVF u (false :: r) s
    (by rw [hY, MultiTapeTM.frame]; simp)
  simp only [readFrameP, Prog.run_seq, Prog.run_prim, Prim.apply]
  refine ⟨?_, ?_, i3.trans (keeps_update (by simp) _)⟩
  · rw [Function.update_self, i1]; rfl
  · rw [Function.update_of_ne hYV.symm, i2]

theorem run_readBits_nil (m : ℕ) (s : Store n) (hY : s Y = []) :
    Prog.run (readBits Y V F m) s Y = [] ∧
    Prog.run (readBits Y V F m) s V = s V ∧
    Keeps [Y, V, F] s (Prog.run (readBits Y V F m) s) := by
  induction m generalizing s with
  | zero => simp [readBits, hY, Keeps.refl]
  | succ m ih =>
    set s1 := Prog.run (.seq (.prim (.tail Y)) (.seq (.prim (.pop Y F)) (.prim (.snocHead V F)))) s
      with hs1
    have e1 : s1 Y = [] := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hYV, hYF, hVF, hYV.symm,
        hYF.symm, hVF.symm, hY]
    have e2 : s1 V = s V := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hYV, hYF, hVF, hYV.symm,
        hYF.symm, hVF.symm, hY]
    have e3 : Keeps [Y, V, F] s s1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, ht.1, ht.2.1, ht.2.2]
    obtain ⟨i1, i2, i3⟩ := ih s1 e1
    rw [readBits, Prog.run_seq, ← hs1]
    exact ⟨i1, i2.trans e2, e3.trans i3⟩

/-- `readFrameP` on a blank tape: nothing is read. -/
theorem run_readFrameP_nil (m : ℕ) (s : Store n) (hY : s Y = []) :
    Prog.run (readFrameP Y V F m) s Y = [] ∧
    Prog.run (readFrameP Y V F m) s V = s V ∧
    Keeps [Y, V, F] s (Prog.run (readFrameP Y V F m) s) := by
  obtain ⟨i1, i2, i3⟩ := run_readBits_nil hYV hYF hVF m s hY
  simp only [readFrameP, Prog.run_seq, Prog.run_prim, Prim.apply]
  refine ⟨?_, ?_, i3.trans (keeps_update (by simp) _)⟩
  · rw [Function.update_self, i1]; rfl
  · rw [Function.update_of_ne hYV.symm, i2]

end Distinct3'

/-! ### Reading an element of a set (a framed unary word) -/

/-- `m` rounds of: if `Jw` starts with `1`, drop two bits of `Jw` and append `1` to `H`. -/
def scanBits (Jw H G : Fin n) : ℕ → Prog n
  | 0 => skipP G
  | m + 1 => .seq (.ifBit Jw (.seq (.prim (.tail Jw)) (.seq (.prim (.tail Jw)) (.prim (.snoc H true))))
      (skipP G)) (scanBits Jw H G m)

/-- **Read the next element** (at most `N`) of a tuple of unary words: `H :=` the element, and drop
its frame from `Jw`. -/
def readElemP (Jw H G : Fin n) (N : ℕ) : Prog n :=
  .seq (.prim (.clear H)) (.seq (scanBits Jw H G N) (.prim (.tail Jw)))

/-- The first element of a list of numbers, in unary (`[]` for the empty list). -/
def headW : List ℕ → List Bool
  | [] => []
  | j :: _ => unary j

section ReadElem

variable {Jw H : Fin n} (G : Fin n) (hJH : Jw ≠ H)
include hJH

omit hJH in
theorem run_scanBits_stop (m : ℕ) (s : Store n) (h : Tape.hd (s Jw) = false) :
    Prog.run (scanBits Jw H G m) s = s := by
  induction m with
  | zero => simp [scanBits]
  | succ m ih => simp [scanBits, Prog.run_ifBit, h, ih]

theorem run_scanBits (m j : ℕ) (hj : j ≤ m) (r : List Bool) (s : Store n)
    (hs : s Jw = MultiTapeTM.frame (unary j) ++ r) :
    Prog.run (scanBits Jw H G m) s Jw = false :: r ∧
    Prog.run (scanBits Jw H G m) s H = s H ++ unary j ∧
    Keeps [Jw, H] s (Prog.run (scanBits Jw H G m) s) := by
  induction m generalizing j s with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [scanBits, hs, unary, MultiTapeTM.frame, Keeps.refl]
  | succ m ih =>
    cases j with
    | zero =>
      have hs' : s Jw = false :: r := by rw [hs]; simp [unary, MultiTapeTM.frame]
      rw [run_scanBits_stop G _ s (by rw [hs']; rfl)]
      simp [hs', unary, Keeps.refl]
    | succ j =>
      have hs' : s Jw = true :: true :: (MultiTapeTM.frame (unary j) ++ r) := by
        rw [hs]; simp [unary, List.replicate_succ, MultiTapeTM.frame_cons]
      set s1 := Prog.run (.seq (.prim (.tail Jw)) (.seq (.prim (.tail Jw)) (.prim (.snoc H true)))) s
        with hs1
      have e1 : s1 Jw = MultiTapeTM.frame (unary j) ++ r := by
        simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hJH, hs']
      have e2 : s1 H = s H ++ [true] := by
        simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hJH.symm]
      have e3 : Keeps [Jw, H] s s1 := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
        simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, ht.1, ht.2]
      obtain ⟨i1, i2, i3⟩ := ih j (by omega) s1 e1
      have hstep : Prog.run (scanBits Jw H G (m + 1)) s = Prog.run (scanBits Jw H G m) s1 := by
        rw [scanBits, Prog.run_seq, Prog.run_ifBit]
        simp only [hs', Tape.hd, List.headD_cons, ↓reduceIte]
        rfl
      rw [hstep]
      refine ⟨i1, ?_, e3.trans i3⟩
      rw [i2, e2]
      simp [unary, List.replicate_succ]

/-- **The run of `readElemP`** on a tuple of unary words of numbers at most `N`. -/
theorem run_readElemP (N : ℕ) (r : List ℕ) (hr : ∀ x ∈ r, x ≤ N) (s : Store n)
    (hs : s Jw = encodeTuple (r.map unary)) :
    Prog.run (readElemP Jw H G N) s Jw = encodeTuple (r.tail.map unary) ∧
    Prog.run (readElemP Jw H G N) s H = headW r ∧
    Keeps [Jw, H] s (Prog.run (readElemP Jw H G N) s) := by
  set s0 := Prog.run (.prim (.clear H)) s with hs0
  have k0 : Keeps [Jw, H] s s0 := keeps_update (by simp) _
  have h0J : s0 Jw = s Jw := by simp [hs0, Prog.run_prim, Prim.apply, Function.update_apply, hJH]
  have h0H : s0 H = [] := by simp [hs0, Prog.run_prim, Prim.apply]
  have hrun : Prog.run (readElemP Jw H G N) s =
      Prog.run (.prim (.tail Jw)) (Prog.run (scanBits Jw H G N) s0) := rfl
  cases r with
  | nil =>
    have hJ : s0 Jw = [] := by rw [h0J, hs]; rfl
    rw [hrun, run_scanBits_stop G N s0 (by rw [hJ]; rfl)]
    refine ⟨?_, ?_, k0.trans (keeps_update (by simp) _)⟩
    · simp [Prog.run_prim, Prim.apply, hJ]; rfl
    · simp [Prog.run_prim, Prim.apply, Function.update_apply, hJH.symm, h0H, headW]
  | cons j rest =>
    have hJ : s0 Jw = MultiTapeTM.frame (unary j) ++ encodeTuple (rest.map unary) := by
      rw [h0J, hs, List.map_cons, Tape.Prog.encodeTuple_cons]
    obtain ⟨i1, i2, i3⟩ := run_scanBits G hJH N j (hr j (by simp)) _ s0 hJ
    rw [hrun]
    refine ⟨?_, ?_, k0.trans (i3.trans (keeps_update (by simp) _))⟩
    · simp [Prog.run_prim, Prim.apply, i1]
    · simp [Prog.run_prim, Prim.apply, Function.update_apply, hJH.symm, i2, h0H, headW]

end ReadElem

/-! ### The membership bits of a set -/

/-- One round of the membership loop: `C := C ++ [1]` (the next index `i`), `F := [H = C]`,
`M := M ++ F`, and if the element `H` was found, read the next element. -/
def memStep (Jw H C F M G : Fin n) (N : ℕ) : Prog n :=
  .seq (.prim (.snoc C true)) (.seq (.prim (.eq H C F)) (.seq (.prim (.snocHead M F))
    (.ifBit F (readElemP Jw H G N) (skipP G))))

/-- `m` rounds of the membership loop. -/
def memLoop (Jw H C F M G : Fin n) (N : ℕ) : ℕ → Prog n
  | 0 => skipP G
  | m + 1 => .seq (memLoop Jw H C F M G N m) (memStep Jw H C F M G N)

/-- **The membership bits**: from `Jw = encFinset J`, `M := [decide (i ∈ J) | i = 1 … N]`. -/
def memP (Jw H C F M G : Fin n) (N : ℕ) : Prog n :=
  .seq (readElemP Jw H G N) (memLoop Jw H C F M G N N)

/-- The invariant of the membership loop after `m` rounds, with the elements `r` of `L` above `m`
still to be met. -/
structure MemInv {Jw H C M : Fin n} (L : List ℕ) (N m : ℕ) (r : List ℕ) (s : Store n) : Prop where
  hC : s C = unary m
  hM : s M = (List.range' 1 m).map fun i => decide (i ∈ L)
  hH : s H = headW r
  hJ : s Jw = encodeTuple (r.tail.map unary)
  sorted : r.Pairwise (· < ·)
  above : ∀ x ∈ r, m < x ∧ x ≤ N
  rest : ∀ x, m < x → (x ∈ L ↔ x ∈ r)

theorem unary_inj {a b : ℕ} (h : unary a = unary b) : a = b := by
  have := congrArg List.length h
  simpa [unary] using this

theorem headW_eq_unary_iff {L r : List ℕ} {m : ℕ} (hs : r.Pairwise (· < ·)) (ha : ∀ x ∈ r, m < x)
    (hr : ∀ x, m < x → (x ∈ L ↔ x ∈ r)) : headW r = unary (m + 1) ↔ m + 1 ∈ L := by
  rw [hr (m + 1) (by omega)]
  cases r with
  | nil => simp [headW, unary]
  | cons j rest =>
    simp only [headW, List.mem_cons]
    constructor
    · intro h; exact Or.inl (unary_inj h).symm
    · rintro (h | h)
      · rw [h]
      · have h1 := List.rel_of_pairwise_cons hs h
        have h2 := ha j (by simp)
        omega

section Mem

variable {Jw H C F M : Fin n} (G : Fin n)
  (hJH : Jw ≠ H) (hJC : Jw ≠ C) (hJF : Jw ≠ F) (hJM : Jw ≠ M) (hHC : H ≠ C) (hHF : H ≠ F)
  (hHM : H ≠ M) (hCF : C ≠ F) (hCM : C ≠ M) (hFM : F ≠ M)
include hJH hJC hJF hJM hHC hHF hHM hCF hCM hFM

theorem run_memStep (L : List ℕ) (N m : ℕ) (r : List ℕ) (s : Store n)
    (hI : MemInv (Jw := Jw) (H := H) (C := C) (M := M) L N m r s) :
    ∃ r', MemInv (Jw := Jw) (H := H) (C := C) (M := M) L N (m + 1) r'
        (Prog.run (memStep Jw H C F M G N) s) ∧
      Keeps [Jw, H, C, F, M] s (Prog.run (memStep Jw H C F M G N) s) := by
  set b := decide (m + 1 ∈ L) with hb
  set s3 := Prog.run (.seq (.prim (.snoc C true)) (.seq (.prim (.eq H C F)) (.prim (.snocHead M F)))) s
    with hs3
  have hbeq : decide (headW r = unary m ++ [true]) = b := by
    rw [show unary m ++ [true] = unary (m + 1) by simp [unary, List.replicate_succ']]
    exact decide_eq_decide.mpr (headW_eq_unary_iff hI.sorted (fun x hx => (hI.above x hx).1) hI.rest)
  have e3F : s3 F = [b] := by
    simp [hs3, Prog.run_prim, Prim.apply, Function.update_apply, hHC, hHF, hCF, hFM,
      hHC.symm, hHF.symm, hCF.symm, hFM.symm, hI.hH, hI.hC, hbeq]
  have e3M : s3 M = s M ++ [b] := by
    simp [hs3, Prog.run_prim, Prim.apply, Function.update_apply, hHM, hCM, hFM, hCF.symm,
      hHM.symm, hCM.symm, hFM.symm, hHC, hHC.symm, hHF, hHF.symm, hI.hH, hI.hC, hbeq]
  have e3C : s3 C = unary (m + 1) := by
    simp [hs3, Prog.run_prim, Prim.apply, Function.update_apply, hCF, hCM, hCF.symm, hCM.symm,
      hI.hC, unary, List.replicate_succ']
  have e3H : s3 H = s H := by
    simp [hs3, Prog.run_prim, Prim.apply, Function.update_apply, hHC, hHF, hHM]
  have e3J : s3 Jw = s Jw := by
    simp [hs3, Prog.run_prim, Prim.apply, Function.update_apply, hJC, hJF, hJM]
  have k3 : Keeps [Jw, H, C, F, M] s s3 := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    simp [hs3, Prog.run_prim, Prim.apply, Function.update_apply, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]
  have hrun : Prog.run (memStep Jw H C F M G N) s =
      Prog.run (.ifBit F (readElemP Jw H G N) (skipP G)) s3 := rfl
  have hM' : s M ++ [b] = (List.range' 1 (m + 1)).map fun i => decide (i ∈ L) := by
    rw [hI.hM, List.range'_concat, List.map_append, List.map_singleton, hb]
    simp [Nat.add_comm]
  rw [hrun, Prog.run_ifBit, e3F]
  cases hbv : b
  · -- `m + 1 ∉ L`: the remaining elements stay
    have hnot : m + 1 ∉ L := by simpa [hb] using hbv
    simp only [Tape.hd, List.headD_cons, Bool.false_eq_true, ↓reduceIte, run_skipP]
    refine ⟨r, ⟨e3C, ?_, e3H.trans hI.hH, e3J.trans hI.hJ, hI.sorted, ?_, ?_⟩, k3⟩
    · rw [e3M, ← hM', hbv]
    · intro x hx
      have := hI.above x hx
      refine ⟨?_, this.2⟩
      rcases Nat.lt_or_ge (m + 1) x with h | h
      · exact h
      · exfalso; apply hnot
        rw [hI.rest (m + 1) (by omega)]
        rwa [show x = m + 1 by omega] at hx
    · intro x hx
      exact hI.rest x (by omega)
  · -- `m + 1 ∈ L`: it is the first remaining element; read the next one
    have hin : m + 1 ∈ L := by simpa [hb] using hbv
    simp only [Tape.hd, List.headD_cons, ↓reduceIte]
    have hrJ : s3 Jw = encodeTuple (r.tail.map unary) := e3J.trans hI.hJ
    obtain ⟨i1, i2, i3⟩ := run_readElemP G hJH N r.tail
      (fun x hx => (hI.above x (List.mem_of_mem_tail hx)).2) s3 hrJ
    have hhead : r.head? = some (m + 1) := by
      have h := (headW_eq_unary_iff hI.sorted (fun x hx => (hI.above x hx).1) hI.rest).mpr hin
      cases r with
      | nil => simp [headW, unary] at h
      | cons j rest => simp [headW] at h; rw [unary_inj h]; rfl
    obtain ⟨rest, hr⟩ : ∃ rest, r = (m + 1) :: rest := by
      cases r with
      | nil => simp at hhead
      | cons j rest => simp at hhead; exact ⟨rest, by rw [hhead]⟩
    subst hr
    have hsr := hI.sorted
    rw [List.pairwise_cons] at hsr
    refine ⟨rest, ⟨?_, ?_, ?_, ?_, hsr.2, ?_, ?_⟩, k3.trans (i3.mono (by simp))⟩
    · rw [i3 C (by simp [hJC.symm, hHC.symm]), e3C]
    · rw [i3 M (by simp [hJM.symm, hHM.symm]), e3M, ← hM', hbv]
    · rw [i2]; rfl
    · rw [i1]; rfl
    · intro x hx
      exact ⟨hsr.1 x hx, (hI.above x (by simp [hx])).2⟩
    · intro x hx
      rw [hI.rest x (by omega)]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact Or.inr

theorem run_memLoop (L : List ℕ) (N : ℕ) : ∀ (m : ℕ) (r : List ℕ) (s : Store n),
    MemInv (Jw := Jw) (H := H) (C := C) (M := M) L N 0 r s →
    ∃ r', MemInv (Jw := Jw) (H := H) (C := C) (M := M) L N m r'
        (Prog.run (memLoop Jw H C F M G N m) s) ∧
      Keeps [Jw, H, C, F, M] s (Prog.run (memLoop Jw H C F M G N m) s)
  | 0, r, s, hI => ⟨r, by simpa [memLoop] using hI, by simp [memLoop, Keeps.refl]⟩
  | m + 1, r, s, hI => by
    obtain ⟨r1, h1, k1⟩ := run_memLoop L N m r s hI
    obtain ⟨r2, h2, k2⟩ := run_memStep G hJH hJC hJF hJM hHC hHF hHM hCF hCM hFM L N m r1 _ h1
    exact ⟨r2, h2, k1.trans k2⟩

/-- **The run of `memP`**: for a strictly increasing list `L` of numbers in `1 … N` encoded on `Jw`
(and `C`, `M` blank), `M := [decide (i ∈ L) | i = 1 … N]`. -/
theorem run_memP (L : List ℕ) (N : ℕ) (hL : L.Pairwise (· < ·)) (hLN : ∀ x ∈ L, 1 ≤ x ∧ x ≤ N)
    (s : Store n) (hJ : s Jw = encodeTuple (L.map unary)) (hC : s C = []) (hM : s M = []) :
    Prog.run (memP Jw H C F M G N) s M = (List.range' 1 N).map (fun i => decide (i ∈ L)) ∧
      Keeps [Jw, H, C, F, M] s (Prog.run (memP Jw H C F M G N) s) := by
  obtain ⟨i1, i2, i3⟩ := run_readElemP G hJH N L (fun x hx => (hLN x hx).2) s hJ
  set s0 := Prog.run (readElemP Jw H G N) s with hs0
  have hI : MemInv (Jw := Jw) (H := H) (C := C) (M := M) L N 0 L s0 := by
    refine ⟨?_, ?_, i2, i1, hL, fun x hx => ⟨by have := (hLN x hx).1; omega, (hLN x hx).2⟩,
      fun x _ => Iff.rfl⟩
    · rw [i3 C (by simp [hJC.symm, hHC.symm]), hC]; rfl
    · rw [i3 M (by simp [hJM.symm, hHM.symm]), hM]; rfl
  obtain ⟨r', h', k'⟩ := run_memLoop G hJH hJC hJF hJM hHC hHF hHM hCF hCM hFM L N N L s0 hI
  exact ⟨h'.hM, (i3.mono (by simp)).trans k'⟩

end Mem

/-! ### Multiplication by a constant and the product loop -/

theorem length_cxorW (acc w : List Bool) (cs : List (List Bool)) :
    (cxorW acc w cs).length = acc.length := by
  induction cs generalizing acc w with
  | nil => simp
  | cons c cs ih =>
    cases w with
    | nil => simp
    | cons x w => cases x <;> simp [ih, OTP.length_xorWord]

/-- **Multiplication by a constant**: `V := cxorW 0^k V cs` (with `R0` as the accumulator). -/
def mulP (V R0 F K : Fin n) (k : ℕ) (cs : List (List Bool)) : Prog n :=
  .seq (Prog.putW R0 (List.replicate k false)) (.seq (cxP R0 V F K cs) (.prim (.copy V R0)))

/-- One round of the product loop: pop a membership bit of `Z` into `F`; if `act` and the bit is
set, multiply `V` by the constant `cs`. -/
def innerStep (Z V R0 F K G : Fin n) (k : ℕ) (act : Bool) (cs : List (List Bool)) : Prog n :=
  .seq (.prim (.pop Z F)) (if act then .ifBit F (mulP V R0 F K k cs) (skipP G) else skipP G)

/-- **The product loop** of the index `j`: for every index `i ≠ j` of the list whose membership bit
(popped from `Z`) is set, multiply `V` by the constant `cst j i`. -/
def innerP (Z V R0 F K G : Fin n) (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (j : ℕ) :
    List ℕ → Prog n
  | [] => skipP G
  | i :: is => .seq (innerStep Z V R0 F K G k (decide (i ≠ j)) (cst j i)) (innerP Z V R0 F K G k cst j is)

/-- The semantics of the product loop. -/
def innerSem (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (j : ℕ) :
    List Bool → List ℕ → List Bool → List Bool
  | v, i :: is, b :: bs =>
    innerSem k cst j (if i ≠ j ∧ b = true then cxorW (List.replicate k false) v (cst j i) else v) is bs
  | v, _, _ => v

section Inner

variable {Z V R0 F K : Fin n} (G : Fin n)
  (hZV : Z ≠ V) (hZR : Z ≠ R0) (hZF : Z ≠ F) (hZK : Z ≠ K) (hVR : V ≠ R0) (hVF : V ≠ F)
  (hVK : V ≠ K) (hRF : R0 ≠ F) (hRK : R0 ≠ K) (hFK : F ≠ K)

include hVR hVF hVK hRF hRK in
theorem run_mulP (k : ℕ) (cs : List (List Bool)) (s : Store n) :
    Prog.run (mulP V R0 F K k cs) s V = cxorW (List.replicate k false) (s V) cs ∧
    Keeps [V, R0, F, K] s (Prog.run (mulP V R0 F K k cs) s) := by
  set s0 := Prog.run (Prog.putW R0 (List.replicate k false)) s with hs0
  have h0R : s0 R0 = List.replicate k false := by rw [hs0, Prog.run_putW]; simp
  have h0V : s0 V = s V := by rw [hs0, Prog.run_putW, Function.update_of_ne hVR]
  have k0 : Keeps [V, R0, F, K] s s0 := by rw [hs0, Prog.run_putW]; exact keeps_update (by simp) _
  obtain ⟨i1, _, i3⟩ := run_cxP hVR.symm hRF hRK hVF hVK cs s0
  have hrun : Prog.run (mulP V R0 F K k cs) s =
      Prog.run (.prim (.copy V R0)) (Prog.run (cxP R0 V F K cs) s0) := rfl
  rw [hrun]
  refine ⟨?_, k0.trans ((i3.mono (by simp)).trans (keeps_update (by simp) _))⟩
  simp [Prog.run_prim, Prim.apply, i1, h0R, h0V]

include hZV hZR hZF hZK hVR hVF hVK hRF hRK in
/-- **The run of the product loop**: `V := innerSem k cst j V is Z` (for `|Z| = |is|`). -/
theorem run_innerP (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (j : ℕ) (is : List ℕ) (s : Store n)
    (hZ : (s Z).length = is.length) :
    Prog.run (innerP Z V R0 F K G k cst j is) s V = innerSem k cst j (s V) is (s Z) ∧
    Keeps [Z, V, R0, F, K] s (Prog.run (innerP Z V R0 F K G k cst j is) s) := by
  induction is generalizing s with
  | nil => simp [innerP, innerSem, Keeps.refl]
  | cons i is ih =>
    obtain ⟨x, z, hxz⟩ : ∃ x z, s Z = x :: z := by
      cases h : s Z with
      | nil => rw [h] at hZ; simp at hZ
      | cons x z => exact ⟨x, z, rfl⟩
    set s1 := Prog.run (.prim (.pop Z F)) s with hs1
    have e1Z : s1 Z = z := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hZF, hxz]
    have e1V : s1 V = s V := by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, hZV.symm, hVF]
    have e1F : Tape.hd (s1 F) = x := by
      simp [hs1, Prog.run_prim, Prim.apply, hxz, Tape.hd]
    have k1 : Keeps [Z, V, R0, F, K] s s1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, ht.1, ht.2.2.2.1]
    set s2 := Prog.run (if decide (i ≠ j) then .ifBit F (mulP V R0 F K k (cst j i)) (skipP G)
      else skipP G) s1 with hs2
    have e2 : s2 V = (if i ≠ j ∧ x = true then cxorW (List.replicate k false) (s V) (cst j i)
        else s V) ∧ Keeps [Z, V, R0, F, K] s1 s2 ∧ s2 Z = z := by
      obtain ⟨m1, m2⟩ := run_mulP hVR hVF hVK hRF hRK k (cst j i) s1
      by_cases hij : i ≠ j
      · have hif : s2 = Prog.run (.ifBit F (mulP V R0 F K k (cst j i)) (skipP G)) s1 := by
          rw [hs2]; simp [hij]
        rw [hif, Prog.run_ifBit, e1F]
        cases x
        · simp only [Bool.false_eq_true, ↓reduceIte, run_skipP, and_false]
          exact ⟨e1V, Keeps.refl _ _, e1Z⟩
        · simp only [↓reduceIte, and_true]
          refine ⟨by rw [m1, e1V]; simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte], m2.mono (by simp), ?_⟩
          rw [m2 Z (by simp [hZV, hZR, hZF, hZK]), e1Z]
      · have hif : s2 = Prog.run (skipP G) s1 := by
          rw [hs2]; simp [hij]
        rw [hif, run_skipP]
        refine ⟨?_, Keeps.refl _ _, e1Z⟩
        rw [e1V]; simp only [hij, false_and, ↓reduceIte]
    obtain ⟨i1, i2⟩ := ih s2 (by rw [e2.2.2]; rw [hxz] at hZ; simpa using hZ)
    have hrun : Prog.run (innerP Z V R0 F K G k cst j (i :: is)) s =
        Prog.run (innerP Z V R0 F K G k cst j is) s2 := rfl
    rw [hrun]
    refine ⟨?_, k1.trans (e2.2.1.trans i2)⟩
    rw [i1, e2.1, e2.2.2, hxz]
    rfl

end Inner

/-! ### The sum loop of the combiner -/

/-- The body of the sum loop for the index `j`: read the next share into `V`, multiply it by the
constants of the other members (`innerP`, over the indices `1 … N` with the membership bits copied
from `M` to `Z`), and XOR it into `ACC`. -/
def outerBody (Z Y V R0 F K ACC M G : Fin n) (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N j : ℕ) :
    Prog n :=
  .seq (.prim (.clear V)) (.seq (readFrameP Y V F k) (.seq (.prim (.copy Z M))
    (.seq (innerP Z V R0 F K G k cst j (List.range' 1 N)) (.prim (.carry OTP.xorOp ACC V)))))

/-- **The sum loop**: for every index `j` of the list whose membership bit (popped from `M2`) is
set, run `outerBody j`. -/
def outerP (M2 Z Y V R0 F K ACC M G : Fin n) (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N : ℕ) :
    List ℕ → Prog n
  | [] => skipP G
  | j :: js => .seq (.seq (.prim (.pop M2 F)) (.ifBit F (outerBody Z Y V R0 F K ACC M G k cst N j)
      (skipP G))) (outerP M2 Z Y V R0 F K ACC M G k cst N js)

/-- The semantics of the sum loop: the shares `ys` are consumed in order. -/
def outerSem (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N : ℕ) (ms : List Bool) :
    List Bool → List (List Bool) → List ℕ → List Bool → List Bool
  | acc, ys, j :: js, b :: bs =>
    if b then outerSem k cst N ms
        (OTP.xorWord acc (innerSem k cst j (ys.headD []) (List.range' 1 N) ms)) ys.tail js bs
    else outerSem k cst N ms acc ys js bs
  | acc, _, _, _ => acc

section Outer

variable {M2 Z Y V R0 F K ACC M : Fin n} (G : Fin n)
  (hd : [M2, Z, Y, V, R0, F, K, ACC, M].Nodup)
include hd

/-- **The run of the sum loop**: `ACC := outerSem … ACC ys js M2` for `Y = encodeTuple ys` (shares
of `k` bits), `M = ms` with `|ms| = N`, `|M2| = |js|`. -/
theorem run_outerP (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N : ℕ) (ms : List Bool)
    (hms : ms.length = N) (js : List ℕ) (ys : List (List Bool)) (hys : ∀ y ∈ ys, y.length = k)
    (s : Store n) (hM : s M = ms) (hM2 : (s M2).length = js.length) (hY : s Y = encodeTuple ys) :
    Prog.run (outerP M2 Z Y V R0 F K ACC M G k cst N js) s ACC =
        outerSem k cst N ms (s ACC) ys js (s M2) ∧
      Keeps [M2, Z, Y, V, R0, F, K, ACC] s (Prog.run (outerP M2 Z Y V R0 F K ACC M G k cst N js) s) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hd
  obtain ⟨⟨h12, h13, h14, h15, h16, h17, h18, h19⟩, ⟨h23, h24, h25, h26, h27, h28, h29⟩,
    ⟨h34, h35, h36, h37, h38, h39⟩, ⟨h45, h46, h47, h48, h49⟩, ⟨h56, h57, h58, h59⟩,
    ⟨h67, h68, h69⟩, ⟨h78, h79⟩, h89⟩ := hd
  induction js generalizing s ys with
  | nil => simp [outerP, outerSem, Keeps.refl]
  | cons j js ih =>
    obtain ⟨x, z, hxz⟩ : ∃ x z, s M2 = x :: z := by
      cases h : s M2 with
      | nil => rw [h] at hM2; simp at hM2
      | cons x z => exact ⟨x, z, rfl⟩
    set s1 := Prog.run (.prim (.pop M2 F)) s with hs1
    have k1 : Keeps [M2, Z, Y, V, R0, F, K, ACC] s s1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, ht.1, ht.2.2.2.2.2.1]
    have e1M2 : s1 M2 = z := by simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, h16, hxz]
    have e1F : Tape.hd (s1 F) = x := by simp [hs1, Prog.run_prim, Prim.apply, hxz, Tape.hd]
    have e1 : ∀ t, t ≠ M2 → t ≠ F → s1 t = s t := fun t h h' => by
      simp [hs1, Prog.run_prim, Prim.apply, Function.update_apply, h, h']
    set s2 := Prog.run (.ifBit F (outerBody Z Y V R0 F K ACC M G k cst N j) (skipP G)) s1 with hs2
    have e2 : s2 ACC = (if x then OTP.xorWord (s ACC)
          (innerSem k cst j (ys.headD []) (List.range' 1 N) ms) else s ACC) ∧
        s2 Y = (if x then encodeTuple ys.tail else encodeTuple ys) ∧
        s2 M = ms ∧ s2 M2 = z ∧ Keeps [M2, Z, Y, V, R0, F, K, ACC] s1 s2 := by
      cases x
      · simp only [hs2, Prog.run_ifBit, e1F, Bool.false_eq_true, ↓reduceIte, run_skipP]
        exact ⟨e1 ACC (Ne.symm h18) (Ne.symm h68), (e1 Y (Ne.symm h13) h36).trans hY,
          (e1 M (Ne.symm h19) (Ne.symm h69)).trans hM, e1M2, Keeps.refl _ _⟩
      · simp only [hs2, Prog.run_ifBit, e1F, ↓reduceIte]
        set t0 := Prog.run (.prim (.clear V)) s1 with ht0
        have t0k : Keeps [M2, Z, Y, V, R0, F, K, ACC] s1 t0 := keeps_update (by simp) _
        have t0V : t0 V = [] := by simp [ht0, Prog.run_prim, Prim.apply]
        have t0o : ∀ t, t ≠ V → t0 t = s1 t := fun t h => by
          simp [ht0, Prog.run_prim, Prim.apply, Function.update_apply, h]
        have t0Y : t0 Y = encodeTuple ys := by rw [t0o Y h34, e1 Y (Ne.symm h13) h36, hY]
        -- read the next share
        set t1 := Prog.run (readFrameP Y V F k) t0 with ht1
        have t1p : t1 Y = encodeTuple ys.tail ∧ t1 V = ys.headD [] ∧ Keeps [Y, V, F] t0 t1 := by
          cases ys with
          | nil =>
            obtain ⟨a1, a2, a3⟩ := run_readFrameP_nil h34 h36 h46 k t0 (by rw [t0Y]; rfl)
            exact ⟨by rw [ht1]; exact a1, by rw [ht1, a2, t0V]; rfl, by rw [ht1]; exact a3⟩
          | cons y ys' =>
            have hyk : y.length = k := hys y (by simp)
            obtain ⟨a1, a2, a3⟩ := run_readFrameP h34 h36 h46 y (encodeTuple ys') t0
              (by rw [t0Y, Tape.Prog.encodeTuple_cons])
            rw [hyk] at a1 a2 a3
            exact ⟨by rw [ht1]; exact a1, by rw [ht1, a2, t0V]; rfl, by rw [ht1]; exact a3⟩
        have t1o : ∀ t, t ≠ Y → t ≠ V → t ≠ F → t1 t = t0 t := fun t h h' h'' =>
          t1p.2.2 t (by simp [h, h', h''])
        -- copy the membership bits
        set t2 := Prog.run (.prim (.copy Z M)) t1 with ht2
        have t2Z : t2 Z = ms := by
          simp only [ht2, Prog.run_prim, Prim.apply, Function.update_self]
          rw [t1o M (Ne.symm h39) (Ne.symm h49) (Ne.symm h69), t0o M (Ne.symm h49),
            e1 M (Ne.symm h19) (Ne.symm h69), hM]
        have t2o : ∀ t, t ≠ Z → t2 t = t1 t := fun t h => by
          simp [ht2, Prog.run_prim, Prim.apply, Function.update_apply, h]
        -- the products
        set t3 := Prog.run (innerP Z V R0 F K G k cst j (List.range' 1 N)) t2 with ht3
        obtain ⟨u1, u2⟩ := run_innerP G h24 h25 h26 h27 h45 h46 h47 h56 h57 k cst j
          (List.range' 1 N) t2 (by rw [t2Z, hms]; simp)
        rw [← ht3] at u1 u2
        have t3V : t3 V = innerSem k cst j (ys.headD []) (List.range' 1 N) ms := by
          rw [u1, t2Z, t2o V (Ne.symm h24), t1p.2.1]
        have t3ACC : t3 ACC = s ACC := by
          rw [u2 ACC (by simp [h12, Ne.symm h12, h13, Ne.symm h13, h14, Ne.symm h14, h15, Ne.symm h15, h16, Ne.symm h16, h17, Ne.symm h17, h18, Ne.symm h18, h19, Ne.symm h19, h23, Ne.symm h23, h24, Ne.symm h24, h25, Ne.symm h25, h26, Ne.symm h26, h27, Ne.symm h27, h28, Ne.symm h28, h29, Ne.symm h29, h34, Ne.symm h34, h35, Ne.symm h35, h36, Ne.symm h36, h37, Ne.symm h37, h38, Ne.symm h38, h39, Ne.symm h39, h45, Ne.symm h45, h46, Ne.symm h46, h47, Ne.symm h47, h48, Ne.symm h48, h49, Ne.symm h49, h56, Ne.symm h56, h57, Ne.symm h57, h58, Ne.symm h58, h59, Ne.symm h59, h67, Ne.symm h67, h68, Ne.symm h68, h69, Ne.symm h69, h78, Ne.symm h78, h79, Ne.symm h79, h89, Ne.symm h89])]
          rw [t2o ACC (Ne.symm h28), t1o ACC (Ne.symm h38) (Ne.symm h48) (Ne.symm h68),
            t0o ACC (Ne.symm h48), e1 ACC (Ne.symm h18) (Ne.symm h68)]
        have hrun : Prog.run (outerBody Z Y V R0 F K ACC M G k cst N j) s1 =
            Prog.run (.prim (.carry OTP.xorOp ACC V)) t3 := rfl
        rw [hrun]
        simp only [Prog.run_prim, Prim.apply, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_self, t3V, t3ACC]; rfl
        · rw [Function.update_of_ne h38, u2 Y (by simp [h12, Ne.symm h12, h13, Ne.symm h13, h14, Ne.symm h14, h15, Ne.symm h15, h16, Ne.symm h16, h17, Ne.symm h17, h18, Ne.symm h18, h19, Ne.symm h19, h23, Ne.symm h23, h24, Ne.symm h24, h25, Ne.symm h25, h26, Ne.symm h26, h27, Ne.symm h27, h28, Ne.symm h28, h29, Ne.symm h29, h34, Ne.symm h34, h35, Ne.symm h35, h36, Ne.symm h36, h37, Ne.symm h37, h38, Ne.symm h38, h39, Ne.symm h39, h45, Ne.symm h45, h46, Ne.symm h46, h47, Ne.symm h47, h48, Ne.symm h48, h49, Ne.symm h49, h56, Ne.symm h56, h57, Ne.symm h57, h58, Ne.symm h58, h59, Ne.symm h59, h67, Ne.symm h67, h68, Ne.symm h68, h69, Ne.symm h69, h78, Ne.symm h78, h79, Ne.symm h79, h89, Ne.symm h89]),
            t2o Y (Ne.symm h23), t1p.1]
        · rw [Function.update_of_ne (Ne.symm h89), u2 M (by simp [h12, Ne.symm h12, h13, Ne.symm h13, h14, Ne.symm h14, h15, Ne.symm h15, h16, Ne.symm h16, h17, Ne.symm h17, h18, Ne.symm h18, h19, Ne.symm h19, h23, Ne.symm h23, h24, Ne.symm h24, h25, Ne.symm h25, h26, Ne.symm h26, h27, Ne.symm h27, h28, Ne.symm h28, h29, Ne.symm h29, h34, Ne.symm h34, h35, Ne.symm h35, h36, Ne.symm h36, h37, Ne.symm h37, h38, Ne.symm h38, h39, Ne.symm h39, h45, Ne.symm h45, h46, Ne.symm h46, h47, Ne.symm h47, h48, Ne.symm h48, h49, Ne.symm h49, h56, Ne.symm h56, h57, Ne.symm h57, h58, Ne.symm h58, h59, Ne.symm h59, h67, Ne.symm h67, h68, Ne.symm h68, h69, Ne.symm h69, h78, Ne.symm h78, h79, Ne.symm h79, h89, Ne.symm h89]),
            t2o M (Ne.symm h29), t1o M (Ne.symm h39) (Ne.symm h49) (Ne.symm h69),
            t0o M (Ne.symm h49), e1 M (Ne.symm h19) (Ne.symm h69), hM]
        · rw [Function.update_of_ne h18, u2 M2 (by simp [h12, Ne.symm h12, h13, Ne.symm h13, h14, Ne.symm h14, h15, Ne.symm h15, h16, Ne.symm h16, h17, Ne.symm h17, h18, Ne.symm h18, h19, Ne.symm h19, h23, Ne.symm h23, h24, Ne.symm h24, h25, Ne.symm h25, h26, Ne.symm h26, h27, Ne.symm h27, h28, Ne.symm h28, h29, Ne.symm h29, h34, Ne.symm h34, h35, Ne.symm h35, h36, Ne.symm h36, h37, Ne.symm h37, h38, Ne.symm h38, h39, Ne.symm h39, h45, Ne.symm h45, h46, Ne.symm h46, h47, Ne.symm h47, h48, Ne.symm h48, h49, Ne.symm h49, h56, Ne.symm h56, h57, Ne.symm h57, h58, Ne.symm h58, h59, Ne.symm h59, h67, Ne.symm h67, h68, Ne.symm h68, h69, Ne.symm h69, h78, Ne.symm h78, h79, Ne.symm h79, h89, Ne.symm h89]),
            t2o M2 h12, t1o M2 h13 h14 h16, t0o M2 h14, e1M2]
        · refine t0k.trans ((t1p.2.2.mono (by simp)).trans ?_)
          refine (keeps_update (by simp) _ : Keeps [M2, Z, Y, V, R0, F, K, ACC] t1 t2).trans ?_
          exact (u2.mono (by simp)).trans (keeps_update (by simp) _)
    have hlen : (s2 M2).length = js.length := by
      rw [e2.2.2.2.1]; rw [hxz] at hM2; simpa using hM2
    have hY2 : s2 Y = encodeTuple (if x then ys.tail else ys) := by
      rw [e2.2.1]; split_ifs <;> rfl
    have hys2 : ∀ y ∈ (if x then ys.tail else ys), y.length = k := by
      split_ifs
      · exact fun y hy => hys y (List.mem_of_mem_tail hy)
      · exact hys
    obtain ⟨i1, i2⟩ := ih (if x then ys.tail else ys) hys2 s2 e2.2.2.1 hlen hY2
    have hrun : Prog.run (outerP M2 Z Y V R0 F K ACC M G k cst N (j :: js)) s =
        Prog.run (outerP M2 Z Y V R0 F K ACC M G k cst N js) s2 := rfl
    rw [hrun]
    refine ⟨?_, k1.trans (e2.2.2.2.2.trans i2)⟩
    rw [i1, e2.1, e2.2.2.2.1, hxz]
    cases x <;> rfl

end Outer

/-! ### The share loop -/

/-- One share: `S := A`, `W := R`, `S := cxorW S W cs`, `O := O ++ frame S`. -/
def shareStep (O A R S W F K : Fin n) (k : ℕ) (cs : List (List Bool)) : Prog n :=
  .seq (.prim (.copy S A)) (.seq (.prim (.copy W R)) (.seq (cxP S W F K cs) (emitP O S F k)))

/-- **The share loop**: one share for each index of the list, the constants `cst i`. -/
def shareLoop (O A R S W F K G : Fin n) (k : ℕ) (cst : ℕ → List (List Bool)) : List ℕ → Prog n
  | [] => skipP G
  | i :: is => .seq (shareStep O A R S W F K k (cst i)) (shareLoop O A R S W F K G k cst is)

section Share

variable {O A R S W F K : Fin n} (G : Fin n) (hd : [O, A, R, S, W, F, K].Nodup)
include hd

/-- **The run of the share loop**: `O := O ++ encodeTuple [cxorW A R (cst i) | i ∈ is]`. -/
theorem run_shareLoop (k : ℕ) (cst : ℕ → List (List Bool)) (is : List ℕ) (s : Store n)
    (hA : (s A).length = k) :
    Prog.run (shareLoop O A R S W F K G k cst is) s O =
        s O ++ encodeTuple (is.map fun i => cxorW (s A) (s R) (cst i)) ∧
      Keeps [O, S, W, F, K] s (Prog.run (shareLoop O A R S W F K G k cst is) s) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hd
  obtain ⟨⟨h12, h13, h14, h15, h16, h17⟩, ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩ := hd
  induction is generalizing s with
  | nil => simp [shareLoop, Keeps.refl, Tape.Prog.encodeTuple_nil]
  | cons i is ih =>
    set s0 := Prog.run (.seq (.prim (.copy S A)) (.prim (.copy W R))) s with hs0
    have s0S : s0 S = s A := by
      simp [hs0, Prog.run_prim, Prim.apply, Function.update_apply, h45, Ne.symm h24]
    have s0W : s0 W = s R := by
      simp [hs0, Prog.run_prim, Prim.apply, Function.update_apply, Ne.symm h35, h34]
    have k0 : Keeps [O, S, W, F, K] s s0 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      simp [hs0, Prog.run_prim, Prim.apply, Function.update_apply, ht.2.1, ht.2.2.1]
    have s0o : ∀ t, t ≠ S → t ≠ W → s0 t = s t := fun t h h' => by
      simp [hs0, Prog.run_prim, Prim.apply, Function.update_apply, h, h']
    obtain ⟨c1, -, c3⟩ := run_cxP h45 h46 h47 h56 h57 (cst i) s0
    set s1 := Prog.run (cxP S W F K (cst i)) s0 with hs1
    have s1S : s1 S = cxorW (s A) (s R) (cst i) := by rw [c1, s0S, s0W]
    have s1o : ∀ t, t ≠ S → t ≠ W → t ≠ F → t ≠ K → s1 t = s t := fun t h1 h2 h3 h4 => by
      rw [c3 t (by simp [h1, h2, h3, h4]), s0o t h1 h2]
    obtain ⟨e1, -, e3⟩ := run_emitP h14 h16 h46 k s1 (by rw [s1S, length_cxorW, hA])
    set s2 := Prog.run (emitP O S F k) s1 with hs2
    have s2A : s2 A = s A := by
      rw [e3 A (by simp [Ne.symm h12, h24, h26]), s1o A h24 h25 h26 h27]
    have s2R : s2 R = s R := by
      rw [e3 R (by simp [Ne.symm h13, h34, h36]), s1o R h34 h35 h36 h37]
    have s2O : s2 O = s O ++ MultiTapeTM.frame (cxorW (s A) (s R) (cst i)) := by
      rw [e1, s1S, s1o O h14 h15 h16 h17]
    obtain ⟨i1, i2⟩ := ih s2 (by rw [s2A, hA])
    have hrun : Prog.run (shareLoop O A R S W F K G k cst (i :: is)) s =
        Prog.run (shareLoop O A R S W F K G k cst is) s2 := rfl
    rw [hrun]
    refine ⟨?_, k0.trans ((c3.mono (by simp)).trans ((e3.mono (by simp)).trans i2))⟩
    rw [i1, s2O, s2A, s2R, List.map_cons, Tape.Prog.encodeTuple_cons, List.append_assoc]

end Share

/-! ### Drawing coins -/

/-- `m` rounds of: flip a coin onto `b`, append it to `r`, clear `b`. -/
def coinsLF (r b : Fin n) : ℕ → Prog n
  | 0 => skipP r
  | m + 1 => .seq (coinsLF r b m) (.seq (.coin b) (.seq (.prim (.snocHead r b)) (.prim (.clear b))))

theorem law_coin' (i : Fin n) (s : Store n) :
    Prog.law (.coin i) s = (Probability.PMF.uniformOfFintype Bool).map fun x => Function.update s i [x] := by
  simp [Prog.law, Prog.denote]

/-- **The law of `coinsLF`**: `m` fair bits appended to `r` (with `b` blank). -/
theorem law_coinsLF {r b : Fin n} (hrb : r ≠ b) : ∀ (m : ℕ) (s : Store n), s b = [] →
    Prog.law (coinsLF r b m) s =
      (BitString.uniformList m).map fun u => Function.update s r (s r ++ u)
  | 0, s, _ => by
    rw [coinsLF, skipP, Prog.law_prim, BitString.uniformList_zero, PMF.pure_map]
    simp [Prim.apply]
  | m + 1, s, hb => by
    rw [coinsLF, Prog.law_seq, law_coinsLF hrb m s hb, PMF.bind_map, BitString.uniformList_snoc,
      PMF.map_bind]
    congr 1
    funext u
    simp only [Function.comp_apply, PMF.map_comp]
    rw [Prog.law_seq, law_coin', PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, Prog.law_seq, Prog.law_prim, PMF.pure_bind, Prim.apply]
    congr 1
    funext t
    simp only [Function.update_apply]
    by_cases htb : t = b
    · subst htb
      simp [hrb.symm, hb]
    · by_cases htr : t = r
      · subst htr; simp [hrb]
      · simp [htb, htr]

/-! ### Structure: loop-free, coin-free, number of primitives -/

section Structure

open Prog

theorem cf_seq {p q : Prog n} (hp : p.CoinFree) (hq : q.CoinFree) : (Prog.seq p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *; exact ⟨hp, hq⟩

theorem cf_ifBit {i : Fin n} {p q : Prog n} (hp : p.CoinFree) (hq : q.CoinFree) :
    (Prog.ifBit i p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *; exact ⟨hp, hq⟩

theorem cf_prim (q : Prim n) : (Prog.prim q).CoinFree := rfl

theorem cf_skipP (i : Fin n) : (skipP i).CoinFree := rfl
theorem lf_skipP (i : Fin n) : (skipP i).LoopFree := trivial
@[simp] theorem pcount_skipP (i : Fin n) : pcount (skipP i) = 1 := rfl

/-- A loop-free program is well formed. -/
theorem wf_of_loopFree : ∀ {p : Prog n}, p.LoopFree → p.WF
  | .prim _, _ => trivial
  | .coin _, _ => trivial
  | .seq _ _, h => ⟨wf_of_loopFree h.1, wf_of_loopFree h.2⟩
  | .ifBlank _ _ _, h => ⟨wf_of_loopFree h.1, wf_of_loopFree h.2⟩
  | .ifBit _ _ _, h => ⟨wf_of_loopFree h.1, wf_of_loopFree h.2⟩
  | .loop _ _, h => h.elim

/-- **States of a loop-free program**: at most `60` per primitive. -/
theorem size_le_of_loopFree : ∀ {p : Prog n}, p.LoopFree → p.size ≤ 60 * pcount p
  | .prim q, _ => by cases q <;> simp [Prog.size, Prim.pad, pcount]
  | .coin _, _ => by simp [Prog.size, pcount]
  | .seq _ _, h => by
    have := size_le_of_loopFree h.1; have := size_le_of_loopFree h.2
    simp only [Prog.size, pcount]; omega
  | .ifBlank _ _ _, h => by
    have := size_le_of_loopFree h.1; have := size_le_of_loopFree h.2
    simp only [Prog.size, pcount]; omega
  | .ifBit _ _ _, h => by
    have := size_le_of_loopFree h.1; have := size_le_of_loopFree h.2
    simp only [Prog.size, pcount]; omega
  | .loop _ _, h => h.elim

variable {S W F K O Y V Jw H C M Z R0 M2 ACC A R G : Fin n}

theorem cf_cxP : ∀ cs, (cxP S W F K cs).CoinFree
  | [] => rfl
  | _ :: cs => cf_seq (cf_seq (cf_prim _) (cf_ifBit (cf_seq (Prog.coinFree_putW _ _) (cf_prim _))
      (cf_skipP _))) (cf_cxP cs)

theorem lf_cxP : ∀ cs, (cxP S W F K cs).LoopFree
  | [] => trivial
  | _ :: cs => ⟨⟨trivial, ⟨Prog.loopFree_putW _ _, trivial⟩, trivial⟩, lf_cxP cs⟩

theorem pcount_cxP (k : ℕ) : ∀ (cs : List (List Bool)), (∀ c ∈ cs, c.length = k) →
    pcount (cxP S W F K cs) = cs.length * (k + 5) + 1
  | [], _ => by simp [cxP]
  | c :: cs, h => by
    have h1 := h c (by simp)
    have h2 := pcount_cxP k cs (fun c' hc' => h c' (by simp [hc']))
    simp only [cxP, cxStep, pcount, Prog.pcount_putW, pcount_skipP, h2, h1, List.length_cons]
    ring

theorem cf_emitBits : ∀ m, (emitBits O S F m).CoinFree
  | 0 => rfl
  | m + 1 => cf_seq (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_prim _))) (cf_emitBits m)

theorem lf_emitBits : ∀ m, (emitBits O S F m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨⟨trivial, trivial, trivial⟩, lf_emitBits m⟩

theorem pcount_emitBits : ∀ m, pcount (emitBits O S F m) = 3 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [emitBits, pcount, pcount_emitBits m]; ring

theorem cf_emitP (m : ℕ) : (emitP O S F m).CoinFree := cf_seq (cf_emitBits m) (cf_prim _)
theorem lf_emitP (m : ℕ) : (emitP O S F m).LoopFree := ⟨lf_emitBits m, trivial⟩
theorem pcount_emitP (m : ℕ) : pcount (emitP O S F m) = 3 * m + 2 := by
  simp only [emitP, pcount, pcount_emitBits]

theorem cf_readBits : ∀ m, (readBits Y V F m).CoinFree
  | 0 => rfl
  | m + 1 => cf_seq (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_prim _))) (cf_readBits m)

theorem lf_readBits : ∀ m, (readBits Y V F m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨⟨trivial, trivial, trivial⟩, lf_readBits m⟩

theorem pcount_readBits : ∀ m, pcount (readBits Y V F m) = 3 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [readBits, pcount, pcount_readBits m]; ring

theorem cf_readFrameP (m : ℕ) : (readFrameP Y V F m).CoinFree := cf_seq (cf_readBits m) (cf_prim _)
theorem lf_readFrameP (m : ℕ) : (readFrameP Y V F m).LoopFree := ⟨lf_readBits m, trivial⟩
theorem pcount_readFrameP (m : ℕ) : pcount (readFrameP Y V F m) = 3 * m + 2 := by
  simp only [readFrameP, pcount, pcount_readBits]

theorem cf_scanBits : ∀ m, (scanBits Jw H G m).CoinFree
  | 0 => rfl
  | m + 1 => cf_seq (cf_ifBit (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_prim _))) (cf_skipP _))
      (cf_scanBits m)

theorem lf_scanBits : ∀ m, (scanBits Jw H G m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, lf_scanBits m⟩

theorem pcount_scanBits : ∀ m, pcount (scanBits Jw H G m) = 5 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [scanBits, pcount, pcount_scanBits m, pcount_skipP]; ring

theorem cf_readElemP (N : ℕ) : (readElemP Jw H G N).CoinFree :=
  cf_seq (cf_prim _) (cf_seq (cf_scanBits N) (cf_prim _))
theorem lf_readElemP (N : ℕ) : (readElemP Jw H G N).LoopFree :=
  ⟨trivial, lf_scanBits N, trivial⟩
theorem pcount_readElemP (N : ℕ) : pcount (readElemP Jw H G N) = 5 * N + 3 := by
  simp only [readElemP, pcount, pcount_scanBits]; ring

theorem cf_memStep (N : ℕ) : (memStep Jw H C F M G N).CoinFree :=
  cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_prim _)
    (cf_ifBit (cf_readElemP N) (cf_skipP _))))
theorem lf_memStep (N : ℕ) : (memStep Jw H C F M G N).LoopFree :=
  ⟨trivial, trivial, trivial, lf_readElemP N, trivial⟩
theorem pcount_memStep (N : ℕ) : pcount (memStep Jw H C F M G N) = 5 * N + 8 := by
  simp only [memStep, pcount, pcount_readElemP, pcount_skipP]; ring

theorem cf_memLoop (N : ℕ) : ∀ m, (memLoop Jw H C F M G N m).CoinFree
  | 0 => rfl
  | m + 1 => cf_seq (cf_memLoop N m) (cf_memStep N)
theorem lf_memLoop (N : ℕ) : ∀ m, (memLoop Jw H C F M G N m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨lf_memLoop N m, lf_memStep N⟩
theorem pcount_memLoop (N : ℕ) : ∀ m, pcount (memLoop Jw H C F M G N m) = m * (5 * N + 8) + 1
  | 0 => by simp [memLoop]
  | m + 1 => by simp only [memLoop, pcount, pcount_memLoop N m, pcount_memStep]; ring

theorem cf_memP (N : ℕ) : (memP Jw H C F M G N).CoinFree :=
  cf_seq (cf_readElemP N) (cf_memLoop N N)
theorem lf_memP (N : ℕ) : (memP Jw H C F M G N).LoopFree :=
  ⟨lf_readElemP N, lf_memLoop N N⟩
theorem pcount_memP (N : ℕ) : pcount (memP Jw H C F M G N) = N * (5 * N + 8) + 5 * N + 4 := by
  simp only [memP, pcount, pcount_readElemP, pcount_memLoop]; ring

theorem cf_mulP (k : ℕ) (cs : List (List Bool)) : (mulP V R0 F K k cs).CoinFree :=
  cf_seq (Prog.coinFree_putW _ _) (cf_seq (cf_cxP cs) (cf_prim _))
theorem lf_mulP (k : ℕ) (cs : List (List Bool)) : (mulP V R0 F K k cs).LoopFree :=
  ⟨Prog.loopFree_putW _ _, lf_cxP cs, trivial⟩
theorem pcount_mulP (k : ℕ) (cs : List (List Bool)) (hcs : cs.length = k)
    (hc : ∀ c ∈ cs, c.length = k) : pcount (mulP V R0 F K k cs) = k * (k + 5) + k + 3 := by
  simp only [mulP, pcount, Prog.pcount_putW, List.length_replicate, pcount_cxP k cs hc, hcs]
  ring

/-- The number of primitives of one round of the product loop, at most. -/
def innerQ (k : ℕ) : ℕ := k * (k + 5) + k + 6

theorem cf_innerP (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (j : ℕ) :
    ∀ is, (innerP Z V R0 F K G k cst j is).CoinFree
  | [] => rfl
  | i :: is => by
    refine cf_seq (cf_seq (cf_prim _) ?_) (cf_innerP k cst j is)
    split_ifs
    · exact cf_ifBit (cf_mulP k _) (cf_skipP _)
    · exact cf_skipP _

theorem lf_innerP (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (j : ℕ) :
    ∀ is, (innerP Z V R0 F K G k cst j is).LoopFree
  | [] => trivial
  | i :: is => by
    refine ⟨⟨trivial, ?_⟩, lf_innerP k cst j is⟩
    split_ifs
    · exact ⟨lf_mulP k _, trivial⟩
    · trivial

theorem pcount_innerP_le (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (j : ℕ)
    (hcst : ∀ i, (cst j i).length = k ∧ ∀ c ∈ cst j i, c.length = k) :
    ∀ is, pcount (innerP Z V R0 F K G k cst j is) ≤ is.length * innerQ k + 1
  | [] => by simp [innerP]
  | i :: is => by
    have ih := pcount_innerP_le k cst j hcst is
    have hm := pcount_mulP (V := V) (R0 := R0) (F := F) (K := K) k (cst j i) (hcst i).1 (hcst i).2
    simp only [innerQ] at ih ⊢
    simp only [innerP, innerStep, pcount, List.length_cons]
    split_ifs
    · simp only [pcount, hm, pcount_skipP]; nlinarith
    · simp only [pcount_skipP]; nlinarith

/-- The number of primitives of one round of the sum loop, at most. -/
def outerR (k N : ℕ) : ℕ := 3 * k + 9 + N * innerQ k

theorem cf_outerP (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N : ℕ) :
    ∀ js, (outerP M2 Z Y V R0 F K ACC M G k cst N js).CoinFree
  | [] => rfl
  | j :: js => cf_seq (cf_seq (cf_prim _) (cf_ifBit (cf_seq (cf_prim _) (cf_seq
      (cf_readFrameP k) (cf_seq (cf_prim _) (cf_seq (cf_innerP k cst j _)
      (cf_prim _))))) (cf_skipP _))) (cf_outerP k cst N js)

theorem lf_outerP (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N : ℕ) :
    ∀ js, (outerP M2 Z Y V R0 F K ACC M G k cst N js).LoopFree
  | [] => trivial
  | j :: js => ⟨⟨trivial, ⟨trivial, lf_readFrameP k, trivial,
      lf_innerP k cst j _, trivial⟩, trivial⟩, lf_outerP k cst N js⟩

theorem pcount_outerP_le (k : ℕ) (cst : ℕ → ℕ → List (List Bool)) (N : ℕ)
    (hcst : ∀ j i, (cst j i).length = k ∧ ∀ c ∈ cst j i, c.length = k) :
    ∀ js, pcount (outerP M2 Z Y V R0 F K ACC M G k cst N js) ≤ js.length * outerR k N + 1
  | [] => by simp [outerP]
  | j :: js => by
    have ih := pcount_outerP_le k cst N hcst js
    have hi := pcount_innerP_le (Z := Z) (V := V) (R0 := R0) (F := F) (K := K) (G := G) k cst j
      (hcst j) (List.range' 1 N)
    simp only [List.length_range'] at hi
    simp only [outerR] at ih ⊢
    simp only [outerP, outerBody, pcount, pcount_readFrameP, pcount_skipP, List.length_cons]
    nlinarith

/-- The number of primitives of one share. -/
def shareP (k L : ℕ) : ℕ := L * (k + 5) + 3 * k + 5

theorem cf_shareLoop (k : ℕ) (cst : ℕ → List (List Bool)) :
    ∀ is, (shareLoop O A R S W F K G k cst is).CoinFree
  | [] => rfl
  | _ :: is => cf_seq (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_cxP _)
      (cf_emitP k)))) (cf_shareLoop k cst is)

theorem lf_shareLoop (k : ℕ) (cst : ℕ → List (List Bool)) :
    ∀ is, (shareLoop O A R S W F K G k cst is).LoopFree
  | [] => trivial
  | _ :: is => ⟨⟨trivial, trivial, lf_cxP _, lf_emitP k⟩, lf_shareLoop k cst is⟩

theorem pcount_shareLoop (k L : ℕ) (cst : ℕ → List (List Bool))
    (hcst : ∀ i, (cst i).length = L ∧ ∀ c ∈ cst i, c.length = k) :
    ∀ is, pcount (shareLoop O A R S W F K G k cst is) = is.length * shareP k L + 1
  | [] => by simp [shareLoop]
  | i :: is => by
    have ih := pcount_shareLoop k L cst hcst is
    simp only [shareLoop, shareStep, pcount, pcount_cxP k _ (hcst i).2, (hcst i).1,
      pcount_emitP, ih, List.length_cons, shareP]
    ring

theorem lf_coinsLF : ∀ m, (coinsLF R G m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨lf_coinsLF m, trivial, trivial, trivial⟩

theorem pcount_coinsLF : ∀ m, pcount (coinsLF R G m) = 3 * m + 1
  | 0 => rfl
  | m + 1 => by simp only [coinsLF, pcount, pcount_coinsLF m]; ring

end Structure

end Shamir

end Foundations
