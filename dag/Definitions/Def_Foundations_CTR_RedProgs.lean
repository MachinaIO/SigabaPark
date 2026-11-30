import Definitions.Def_Foundations_Impl_CTR
import Definitions.Def_Foundations_EtM_CPAFinal
import SigabaNeoStd.Machines.Prog.Arith

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.CTRR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTR

/-! ### The counter in big-endian form -/

theorem bitsVal_append_single : ∀ (l : List Bool) (b : Bool),
    bitsVal (l ++ [b]) = 2 * bitsVal l + b.toNat
  | [], b => by simp [bitsVal]
  | x :: xs, b => by
    simp only [List.cons_append, bitsVal, List.length_append, List.length_singleton,
      bitsVal_append_single xs b, pow_succ]
    ring

theorem bitsVal_reverse_funWord : ∀ (n : ℕ) (z : Fin n → Bool),
    bitsVal (PRF.funWord z).reverse = (BitString.equivFin n z : ℕ)
  | 0, z => by
    have h := (BitString.equivFin 0 z).isLt
    simp only [pow_zero, Nat.lt_one_iff] at h
    simp [PRF.funWord, bitsVal, h]
  | n + 1, z => by
    have hz : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    have hw : PRF.funWord z = z 0 :: PRF.funWord (Fin.tail z) := by
      simp only [PRF.funWord, List.ofFn_succ]; rfl
    rw [hw, List.reverse_cons, bitsVal_append_single, bitsVal_reverse_funWord n, hz,
      BitString.val_equivFin_cons]
    simp only [Fin.cons_zero, Fin.tail_cons]
    ring

theorem bitsVal_inj : ∀ (a b : List Bool), a.length = b.length → bitsVal a = bitsVal b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hv => by
    have hl : xs.length = ys.length := by simpa using h
    simp only [bitsVal] at hv
    have h1 := bitsVal_lt xs
    have h2 := bitsVal_lt ys
    rw [← hl] at hv h2
    have hxy : x = y := by
      cases x <;> cases y <;> simp at hv ⊢ <;> omega
    subst hxy
    have : bitsVal xs = bitsVal ys := by omega
    rw [bitsVal_inj xs ys hl this]

/-- The word `0…01` of `n` bits (big-endian one). -/
def oneW (n : ℕ) : List Bool := List.replicate (n - 1) false ++ [true]

theorem length_ctrW (n : ℕ) (x : List Bool) (j : ℕ) : (ctrW n x j).length = n :=
  PRF.funWord_length _

theorem ctr_zero (n : ℕ) (x : Blk n) : ctr n x 0 = x := by
  apply (BitString.equivFin n).injective
  apply Fin.ext
  rw [val_ctr, Nat.add_zero, Nat.mod_eq_of_lt (BitString.equivFin n x).isLt]

theorem ctrW_zero {n : ℕ} {x : List Bool} (hx : x.length = n) : ctrW n x 0 = x := by
  subst hx
  rw [ctrW, ctr_zero, PRF.funWord_wordFun]

theorem ctr_succ (n : ℕ) (x : Blk n) (j : ℕ) :
    (BitString.equivFin n (ctr n x (j + 1)) : ℕ) =
      ((BitString.equivFin n (ctr n x j) : ℕ) + 1) % 2 ^ n := by
  rw [val_ctr, val_ctr, Nat.mod_add_mod, Nat.add_assoc]

/-- **The increment**: adding the big-endian one to the reversed counter word `x + j` gives the
reversed counter word `x + j + 1`. -/
theorem carry_ctrW (n : ℕ) (x : List Bool) (j : ℕ) :
    (carryOp addBit (ctrW n x j).reverse (oneW n)).2 = (ctrW n x (j + 1)).reverse := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have e1 : ctrW 0 x j = [] := List.eq_nil_of_length_eq_zero (length_ctrW 0 x j)
    have e2 : ctrW 0 x (j + 1) = [] := List.eq_nil_of_length_eq_zero (length_ctrW 0 x (j + 1))
    rw [e1, e2]; rfl
  · have hlo : (oneW n).length = n := by simp [oneW]; omega
    have hl : (ctrW n x j).reverse.length = (oneW n).length := by
      rw [List.length_reverse, length_ctrW, hlo]
    have hone : bitsVal (oneW n) = 1 := by
      rw [oneW, bitsVal_append_single]
      have : bitsVal (List.replicate (n - 1) false) = 0 := by
        induction (n - 1) with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, bitsVal, ih]
      simp [this]
    apply bitsVal_inj
    · rw [length_carryOp, List.length_reverse, List.length_reverse, length_ctrW, length_ctrW]
    · rw [bitsVal_add _ _ hl, hone, List.length_reverse, length_ctrW, ctrW, ctrW,
        bitsVal_reverse_funWord, bitsVal_reverse_funWord, ctr_succ]

/-! ### Reversal -/

/-- `o := reverse (take n x) ++ o`, `x := drop n x`. -/
def revN {k : ℕ} (o x : Fin k) : ℕ → Prog k
  | 0 => Prog.nop o
  | n + 1 => .seq (.prim (.consHead o x)) (.seq (.prim (.tail x)) (revN o x n))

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
        rw [← take_one_append_take_tail (s x) n, List.reverse_append, reverse_take_one,
          List.append_assoc]
        simp [List.drop_tail]
      · simp [hi, ho]

theorem lf_revN {k : ℕ} (o x : Fin k) : ∀ n, (revN o x n).LoopFree
  | 0 => by simp [revN, Prog.nop, Prog.LoopFree]
  | n + 1 => ⟨trivial, trivial, lf_revN o x n⟩

theorem cf_revN (o x : Fin 42) : ∀ n, (revN o x n).CoinFree
  | 0 => rfl
  | n + 1 => cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_revN o x n))


/-! ### The views of the handler routine -/

section Views

variable (n m : ℕ)

/-- **The view between two rounds**: the state `[1]` (view `2`), the message `m_b` (`30`), the
part `rem` of it still to be encrypted (`31`), the IV `x` (`32`), the counter `x + j` reversed
(`33`), the pad so far (`34`) and the big-endian one (`40`). -/
def VR (msg rem x : List Bool) (j : ℕ) (pad : List Bool) : Fin 42 → List Bool := fun i =>
  if i = 2 then [true] else if i = 30 then msg else if i = 31 then rem else if i = 32 then x
  else if i = 33 then (ctrW n x j).reverse else if i = 34 then pad else if i = 40 then oneW n
  else []

/-- The view before the query of a round: the query `frame (x + j) ++ 1^m` on `36`, the flag
`28`. -/
def VP (msg rem x : List Bool) (j : ℕ) (pad : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (VR n msg rem x j pad) 36
    (MultiTapeTM.frame (ctrW n x j) ++ List.replicate m true)) 28 [true]

end Views

/-! ### The programs -/

section Progs

variable (b : Bool) (n m N : ℕ)

/-- Stage B, first part: unframe the query (view `36`), parse it as the pair `(m₀, m₁)`, keep `m_b`
on `30` and `31`, and write the template `0^n` of the coins on `4`. -/
def stB1 : Prog 42 :=
  rdN 14 36 21 N ⨾ pairP N ⨾ .prim (.copy 30 (if b then 17 else 16)) ⨾ .prim (.copy 31 30) ⨾
    NumberKit.emitW 4 (List.replicate n false)

/-- Stage B, last part: copy the IV `x` (drawn on `3`) to `32`, its reversal to `33`, write the
one on `40`, and keep only the round tapes. -/
def stB2 : Prog 42 :=
  .prim (.copy 32 3) ⨾ revN 33 3 n ⨾ NumberKit.emitW 40 (oneW n) ⨾ keepP [2, 30, 31, 32, 33, 40]

/-- **Stage B**: parse, select `m_b`, draw `x ←R {0,1}^n` (`coinsAt`), set up the rounds. -/
def stB : Prog 42 := stB1 b n N ⨾ (coinsAt 3 4 5 6 ⨾ stB2 n)

/-- **The preparation of a round**: if the remaining message is not blank, write the query
`frame (x + j) ++ 1^m` on `36` (the counter `33` reversed) and raise the flag `28`. -/
def prepP : Prog 42 :=
  .ifBlank 31 (Prog.nop 2)
    (.prim (.copy 3 33) ⨾ revN 4 3 n ⨾ frmN 36 4 N ⨾ NumberKit.emitW 36 (List.replicate m true) ⨾
      .prim (.snoc 28 true))

/-- **The end of a round**: append the answer (`37`, at most `m` bits) to the pad, drop `m` bits
of the remaining message, increment the counter, clear the query tapes and the flag. -/
def postP : Prog 42 :=
  NumberKit.moveN 34 37 m ⨾ NumberKit.dropN 31 m ⨾ .prim (.carry addBit 33 40) ⨾
    .prim (.clear 36) ⨾ .prim (.clear 37) ⨾ .prim (.clear 28)

/-- **The answer**: `encodeTuple [x, m_b ⊕ pad]` on view `1`, the state kept. -/
def finP : Prog 42 :=
  .prim (.copy 3 30) ⨾ .prim (.carry OTP.xorOp 3 34) ⨾ frmN 1 32 N ⨾ frmN 1 3 N ⨾ keepP [1, 2]

theorem lf_prepP : (prepP n m N).LoopFree :=
  ⟨lf_nop' _, trivial, lf_revN _ _ _, lf_frmN _ _ _, DHM.lf_emitW _ _, trivial⟩

theorem cf_prepP : (prepP n m N).CoinFree :=
  cf_ifBlank' (cf_nop' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_revN _ _ _) (cf_seq2 (cf_frmN _ _ _)
    (cf_seq2 (NumberKit.coinFree_emitW _ _) (cf_prim' _)))))

theorem lf_postP : (postP m).LoopFree :=
  ⟨lf_moveN _ _ _, DHM.lf_dropN _ _, trivial, trivial, trivial, trivial⟩

theorem cf_postP : (postP m).CoinFree :=
  cf_seq2 (NumberKit.coinFree_moveN _ _ _) (cf_seq2 (NumberKit.coinFree_dropN _ _)
    (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_prim' _)))))

theorem lf_finP : (finP N).LoopFree :=
  ⟨trivial, trivial, lf_frmN _ _ _, lf_frmN _ _ _, lf_keepP _⟩

theorem cf_finP : (finP N).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_frmN _ _ _)
    (cf_keepP _))))

theorem lf_stB1 : (stB1 b n N).LoopFree :=
  ⟨lf_rdN _ _ _ _, lf_pairP _, trivial, trivial, DHM.lf_emitW _ _⟩

theorem cf_stB1 : (stB1 b n N).CoinFree :=
  cf_seq2 (cf_rdN _ _ _ _) (cf_seq2 (cf_pairP _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _)
    (NumberKit.coinFree_emitW _ _))))

theorem lf_stB2 : (stB2 n).LoopFree :=
  ⟨trivial, lf_revN _ _ _, DHM.lf_emitW _ _, lf_keepP _⟩

theorem cf_stB2 : (stB2 n).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_revN _ _ _) (cf_seq2 (NumberKit.coinFree_emitW _ _)
    (cf_keepP _)))

theorem wf_stB : (stB b n N).WF :=
  ⟨wf_of_lf _ (lf_stB1 b n N), wf_coinsAt 3 4 5 6 (by decide) (by decide),
    wf_of_lf _ (lf_stB2 n)⟩

end Progs


/-! ### The runs of the round programs -/

section Runs

variable (n m N : ℕ)

theorem VR_apply (msg rem x : List Bool) (j : ℕ) (pad : List Bool) (i : Fin 42) :
    VR n msg rem x j pad i = if i = 2 then [true] else if i = 30 then msg else if i = 31 then rem
      else if i = 32 then x else if i = 33 then (ctrW n x j).reverse else if i = 34 then pad
      else if i = 40 then oneW n else [] := rfl

theorem run_prepP_nil (msg x : List Bool) (j : ℕ) (pad : List Bool) :
    run (prepP n m N) (VR n msg [] x j pad) = VR n msg [] x j pad := by
  rw [prepP, run_ifBlank, if_pos (by simp [VR_apply]), run_nop]

theorem run_prepP_cons (msg rem x : List Bool) (j : ℕ) (pad : List Bool) (hrem : rem ≠ [])
    (hN : n ≤ N) :
    run (prepP n m N) (VR n msg rem x j pad) = VP n m msg rem x j pad := by
  rw [prepP, run_ifBlank, if_neg (by simpa [VR_apply] using hrem)]
  simp only [run_seq, run_prim, Prim.apply]
  rw [run_revN (by decide)]
  rw [run_frmN (by decide) N _ (by
    simp [Function.update_apply, VR_apply, length_ctrW, List.take_of_length_le]; omega)]
  rw [NumberKit.run_emitW]
  funext i
  fin_cases i <;> simp [VP, VR_apply, Function.update_apply, length_ctrW, List.take_of_length_le,
    List.drop_of_length_le]


theorem run_postP (msg rem x : List Bool) (j : ℕ) (pad a : List Bool) :
    run (postP m) (Function.update (VP n m msg rem x j pad) 37 a) =
      VR n msg (rem.drop m) x (j + 1) (pad ++ a.take m) := by
  rw [postP]
  simp only [run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_moveN (by decide), NumberKit.run_dropN]
  funext i
  fin_cases i <;> simp [VP, VR_apply, Function.update_apply, carry_ctrW]

theorem run_finP (msg rem x : List Bool) (j : ℕ) (pad : List Bool) (hx : x.length ≤ N)
    (hm : msg.length ≤ N) :
    run (finP N) (VR n msg rem x j pad) =
      lv (encodeTuple [x, OTP.xorWord msg pad]) [true] := by
  rw [finP]
  simp only [run_seq, run_prim, Prim.apply]
  rw [run_frmN (o := 1) (a := 32) (by decide) N _ (by simpa [Function.update_apply, VR_apply] using hx)]
  rw [run_frmN (o := 1) (a := 3) (by decide) N _ (by
    simp [Function.update_apply, VR_apply, length_carryOp]; omega)]
  funext i
  rw [run_keepP]
  fin_cases i <;> simp [VR_apply, Function.update_apply, lv, encodeTuple_cons, encodeTuple_nil,
    OTP.xorWord]


/-- **Stage B, first part.** -/
theorem run_stB1 (b : Bool) (v : Store 42) (m₀ m₁ : List Bool)
    (h36 : v 36 = MultiTapeTM.frame (encodeTuple [m₀, m₁]))
    (hblank : ∀ i : Fin 42, i ≠ 2 → i ≠ 29 → i ≠ 36 → v i = [])
    (hq : (encodeTuple [m₀, m₁]).length < N) (h0 : m₀.length < N) (h1 : m₁.length < N) :
    let s := run (stB1 b n N) v
    s 30 = (if b then m₁ else m₀) ∧ s 31 = (if b then m₁ else m₀) ∧
      s 4 = List.replicate n false ∧ s 2 = v 2 ∧ s 3 = [] ∧ s 5 = [] ∧ s 6 = [] ∧ s 32 = [] ∧
      s 33 = [] ∧ s 40 = [] := by
  intro s
  set q := encodeTuple [m₀, m₁] with hqd
  have hrd := run_rdN (o := (14 : Fin 42)) (x := 36) (d := 21) (by decide) (by decide) (by decide)
    q [] N v (by rw [h36, List.append_nil]) (hblank 21 (by decide) (by decide) (by decide)) hq
  set s1 := run (rdN 14 36 21 N) v with hs1
  have e1 : ∀ i : Fin 42, i ≠ 14 → i ≠ 36 → s1 i = v i := by
    intro i a c; rw [hrd]; simp [Function.update_apply, a, c]
  have e14 : s1 14 = MultiTapeTM.frame m₀ ++ MultiTapeTM.frame m₁ := by
    rw [hrd]; simp [hblank 14 (by decide) (by decide) (by decide), hqd, encodeTuple_cons,
      encodeTuple_nil]
  have bl : ∀ i : Fin 42, i ≠ 2 → i ≠ 29 → i ≠ 36 → i ≠ 14 → s1 i = [] := by
    intro i a c d e; rw [e1 i e d]; exact hblank i a c d
  obtain ⟨-, -, -, hex⟩ := run_pairP N s1 (bl 16 (by decide) (by decide) (by decide) (by decide))
    (bl 17 (by decide) (by decide) (by decide) (by decide))
    (bl 21 (by decide) (by decide) (by decide) (by decide))
    (bl 22 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨p16, p17⟩ := hex m₀ m₁ e14 h0 h1
  set s2 := run (pairP N) s1 with hs2
  have pres : ∀ j : Fin 42, j ≠ 15 → j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 20 → j ≠ 21 → j ≠ 22 →
      j ≠ 23 → s2 j = s1 j := fun j a c d e f g h i =>
    run_of_preserves _ (lf_pairP N) (pairP_preserves a c d e f g h i N) s1
  have hs : s = Function.update (Function.update (Function.update s2 30
      (s2 (if b then 17 else 16))) 31 (s2 (if b then 17 else 16))) 4
      (s2 4 ++ List.replicate n false) := by
    simp only [s, stB1, run_seq, run_prim, Prim.apply, NumberKit.run_emitW, ← hs1, ← hs2]
    funext i
    simp [Function.update_apply]
  have hb : s2 (if b then 17 else 16) = if b then m₁ else m₀ := by
    cases b <;> simp [p16, p17]
  have q4 : s2 4 = [] := by
    rw [pres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact bl 4 (by decide) (by decide) (by decide) (by decide)
  have qb : ∀ j : Fin 42, j ≠ 2 → j ≠ 29 → j ≠ 36 → j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 17 →
      j ≠ 18 → j ≠ 20 → j ≠ 21 → j ≠ 22 → j ≠ 23 → s2 j = [] := by
    intro j a c d e f g h i k l o r
    rw [pres j f g h i k l o r]; exact bl j a c d e
  have q2 : s2 2 = v 2 := by
    rw [pres 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e1 2 (by decide) (by decide)]
  rw [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, hb, q4, q2] <;>
    exact qb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)


/-- **The law of stage B**: `x ←R {0,1}^n` and the view `VR m_b m_b x 0 []`. -/
theorem law_stB (b : Bool) (v : Store 42) (m₀ m₁ : List Bool)
    (h36 : v 36 = MultiTapeTM.frame (encodeTuple [m₀, m₁]))
    (hblank : ∀ i : Fin 42, i ≠ 2 → i ≠ 29 → i ≠ 36 → v i = []) (hv2 : v 2 = [true])
    (hq : (encodeTuple [m₀, m₁]).length < N) (h0 : m₀.length < N) (h1 : m₁.length < N) :
    Prog.law (stB b n N) v = (uniformWord n).map fun x =>
      VR n (if b then m₁ else m₀) (if b then m₁ else m₀) x 0 [] := by
  obtain ⟨a30, a31, a4, a2, a3, a5, a6, a32, a33, a40⟩ := run_stB1 n N b v m₀ m₁ h36 hblank hq h0 h1
  set s := run (stB1 b n N) v with hs
  rw [stB, Prog.law_seq, law_cf _ (cf_stB1 b n N), PMF.pure_bind, Prog.law_seq,
    law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _ a5 a6, a4,
    List.length_replicate, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hxl : x.length = n := BitString.length_of_mem_support_uniformList hx
  simp only [Function.comp_apply]
  rw [law_cf _ (cf_stB2 n)]
  congr 1
  rw [stB2]
  simp only [run_seq, run_prim, Prim.apply]
  rw [run_revN (by decide), NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  fin_cases i <;> simp [VR_apply, Function.update_apply, a30, a31, a2, a32, a33, a40, a3, hv2,
    ctrW_zero hxl, hxl, List.take_of_length_le]

end Runs

end Foundations.CTRR
