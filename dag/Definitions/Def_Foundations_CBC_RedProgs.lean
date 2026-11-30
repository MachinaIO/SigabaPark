import Definitions.Def_Foundations_CTR_RedMain
import Definitions.Def_Foundations_Impl_CBC_Bound

/-!
# The view programs of the CBC reduction (Boneh–Shoup Theorem 5.4)

The block-cipher adversary `B_b` of `Foundations.CBC.reduction_exists` answers each query
`(m₀, m₁)` of the CPA adversary by one forwarding routine on the layout of the counter-mode
reduction (`Def_Foundations_CTR_RedMain`). This file holds its view programs (42 view tapes):

* `stB` (stage B): parse the pair, keep `m_b` (views `30`, `31`), draw the IV `c₀ ←R {0,1}^n`
  (`coinsAt`), copy it to `33` (the chaining value) and `34` (the ciphertext so far);
* `prepP` (a round): if the remaining message (`31`) is nonblank, write the query
  `frame (m_b[j] ⊕ c_j) ++ 1^n` on `36` and raise the flag `28`;
* `postP`: the answer `c_{j+1}` (view `37`) becomes the chaining value and is appended to the
  ciphertext blocks (`34`); one block of the remaining message is dropped;
* `finP`: the answer `c₀ ‖ c₁ ‖ … ‖ c_v` on view `1`.

The stage-B parsing program `CTRR.stB1` and stage A are reused from counter mode.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.CBCR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTRR

/-! ### The views -/

/-- The query of a round: the next message block xored with the chaining value. -/
def qW (n : ℕ) (rem c : List Bool) : List Bool := OTP.xorWord (rem.take n) c

theorem length_qW (n : ℕ) (rem c : List Bool) : (qW n rem c).length = min n rem.length := by
  simp [qW, OTP.length_xorWord]

/-- **The view between two rounds**: the state `[1]` (view `2`), the message `m_b` (`30`), the
part `rem` of it still to be encrypted (`31`), the chaining value `c` (`33`) and the ciphertext
`c₀ ‖ … ‖ c_j` so far (`34`). -/
def VR (msg rem c pad : List Bool) : Fin 42 → List Bool := fun i =>
  if i = 2 then [true] else if i = 30 then msg else if i = 31 then rem
  else if i = 33 then c else if i = 34 then pad else []

theorem VR_apply (msg rem c pad : List Bool) (i : Fin 42) :
    VR msg rem c pad i = if i = 2 then [true] else if i = 30 then msg else if i = 31 then rem
      else if i = 33 then c else if i = 34 then pad else [] := rfl

/-- The view before the query of a round: the query `frame (rem[0..n) ⊕ c) ++ 1^n` on `36`, the
flag `28`. -/
def VP (n : ℕ) (msg rem c pad : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (VR msg rem c pad) 36
    (MultiTapeTM.frame (qW n rem c) ++ List.replicate n true)) 28 [true]

/-! ### The programs -/

section Progs

variable (b : Bool) (n N : ℕ)

/-- Stage B, last part: copy the IV (drawn on `3`) to `33` (the chaining value) and `34` (the
ciphertext so far), keep only the round tapes. -/
def stB2 : Prog 42 :=
  .prim (.copy 33 3) ⨾ .prim (.copy 34 3) ⨾ keepP [2, 30, 31, 33, 34]

/-- **Stage B**: parse, select `m_b`, draw `c₀ ←R {0,1}^n` (`coinsAt`), set up the rounds. -/
def stB : Prog 42 := stB1 b n N ⨾ (coinsAt 3 4 5 6 ⨾ stB2)

/-- **The preparation of a round**: if the remaining message is not blank, write the query
`frame (rem[0..n) ⊕ c) ++ 1^n` on `36` and raise the flag `28`. -/
def prepP : Prog 42 :=
  .ifBlank 31 (Prog.nop 2)
    (.prim (.copy 3 31) ⨾ NumberKit.moveN 4 3 n ⨾ .prim (.clear 3) ⨾ .prim (.carry OTP.xorOp 4 33) ⨾
      frmN 36 4 N ⨾ NumberKit.emitW 36 (List.replicate n true) ⨾ .prim (.snoc 28 true))

/-- **The end of a round**: the answer (`37`) becomes the chaining value and is appended to the
ciphertext blocks; drop `n` bits of the remaining message; clear the query tapes and the flag. -/
def postP : Prog 42 :=
  .prim (.copy 33 37) ⨾ NumberKit.moveN 34 37 n ⨾ NumberKit.dropN 31 n ⨾ .prim (.clear 36) ⨾
    .prim (.clear 37) ⨾ .prim (.clear 28)

/-- **The answer**: the ciphertext `c₀ ‖ … ‖ c_v` (view `34`) on view `1`, the state kept. -/
def finP : Prog 42 :=
  .prim (.copy 1 34) ⨾ keepP [1, 2]

theorem lf_prepP : (prepP n N).LoopFree :=
  ⟨lf_nop' _, trivial, lf_moveN _ _ _, trivial, trivial, lf_frmN _ _ _, DHM.lf_emitW _ _, trivial⟩

theorem cf_prepP : (prepP n N).CoinFree :=
  cf_ifBlank' (cf_nop' _) (cf_seq2 (cf_prim' _) (cf_seq2 (NumberKit.coinFree_moveN _ _ _)
    (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _)
    (cf_seq2 (NumberKit.coinFree_emitW _ _) (cf_prim' _)))))))

theorem lf_postP : (postP n).LoopFree :=
  ⟨trivial, lf_moveN _ _ _, DHM.lf_dropN _ _, trivial, trivial, trivial⟩

theorem cf_postP : (postP n).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (NumberKit.coinFree_moveN _ _ _) (cf_seq2
    (NumberKit.coinFree_dropN _ _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_prim' _)))))

theorem lf_finP : finP.LoopFree :=
  ⟨trivial, lf_keepP _⟩

theorem cf_finP : finP.CoinFree :=
  cf_seq2 (cf_prim' _) (cf_keepP _)

theorem lf_stB2 : stB2.LoopFree :=
  ⟨trivial, trivial, lf_keepP _⟩

theorem cf_stB2 : stB2.CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_keepP _))

theorem wf_stB : (stB b n N).WF :=
  ⟨wf_of_lf _ (lf_stB1 b n N), wf_coinsAt 3 4 5 6 (by decide) (by decide),
    wf_of_lf _ lf_stB2⟩

end Progs

/-! ### The runs of the round programs -/

section Runs

variable (n N : ℕ)

theorem run_prepP_nil (msg c pad : List Bool) :
    run (prepP n N) (VR msg [] c pad) = VR msg [] c pad := by
  rw [prepP, run_ifBlank, if_pos (by simp [VR_apply]), run_nop]

theorem run_prepP_cons (msg rem c pad : List Bool) (hrem : rem ≠ []) (hN : n ≤ N) :
    run (prepP n N) (VR msg rem c pad) = VP n msg rem c pad := by
  rw [prepP, run_ifBlank, if_neg (by simpa [VR_apply] using hrem)]
  simp only [run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_moveN (by decide)]
  rw [run_frmN (by decide) N _ (by
    simp [Function.update_apply, VR_apply, length_carryOp]; omega)]
  rw [NumberKit.run_emitW]
  funext i
  fin_cases i <;> simp [VP, VR_apply, Function.update_apply, qW, OTP.xorWord]

theorem run_postP (msg rem c pad a : List Bool) :
    run (postP n) (Function.update (VP n msg rem c pad) 37 a) =
      VR msg (rem.drop n) a (pad ++ a.take n) := by
  rw [postP]
  simp only [run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_moveN (by decide), NumberKit.run_dropN]
  funext i
  fin_cases i <;> simp [VP, VR_apply, Function.update_apply]

theorem run_finP (msg rem c pad : List Bool) :
    run finP (VR msg rem c pad) = lv pad [true] := by
  rw [finP]
  simp only [run_seq, run_prim, Prim.apply]
  funext i
  rw [run_keepP]
  fin_cases i <;> simp [VR_apply, Function.update_apply, lv]

/-- **The law of stage B**: `x ←R {0,1}^n` and the view `VR m_b m_b x x`. -/
theorem law_stB (b : Bool) (v : Store 42) (m₀ m₁ : List Bool)
    (h36 : v 36 = MultiTapeTM.frame (encodeTuple [m₀, m₁]))
    (hblank : ∀ i : Fin 42, i ≠ 2 → i ≠ 29 → i ≠ 36 → v i = []) (hv2 : v 2 = [true])
    (hq : (encodeTuple [m₀, m₁]).length < N) (h0 : m₀.length < N) (h1 : m₁.length < N) :
    Prog.law (stB b n N) v = (uniformWord n).map fun x =>
      VR (if b then m₁ else m₀) (if b then m₁ else m₀) x x := by
  obtain ⟨a30, a31, a4, a2, a3, a5, a6, a32, a33, a40⟩ := run_stB1 n N b v m₀ m₁ h36 hblank hq h0 h1
  set s := run (stB1 b n N) v with hs
  rw [stB, Prog.law_seq, law_cf _ (cf_stB1 b n N), PMF.pure_bind, Prog.law_seq,
    law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _ a5 a6, a4,
    List.length_replicate, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  simp only [Function.comp_apply]
  rw [law_cf _ cf_stB2]
  congr 1
  rw [stB2]
  simp only [run_seq, run_prim, Prim.apply]
  funext i
  rw [run_keepP]
  fin_cases i <;> simp [VR_apply, Function.update_apply, a30, a31, a2, hv2]

end Runs

end Foundations.CBCR
