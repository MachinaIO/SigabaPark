import Definitions.Def_Foundations_SchnorrIDC_SimOracle
import Definitions.Def_Foundations_EtM_RedCost
import Definitions.Def_Foundations_Schnorr_Machines

/-!
# Schnorr identification, eavesdropping: the view programs of the simulator's handler routines

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761). The handler routines realizing the joint oracle `ojS`
of `Def_Foundations_SchnorrIDC_SimOracle` are built on the tapes of
`Def_Foundations_EtM_RedCore` (`nT Mc = 45 + mTapes Mc` tapes: query `0`, answer `1`, handler
state `2`, a view of `42` tapes, the machine block of `Mc`). This file contains the closed tape
programs acting on the view and their pure semantics (laws for the coin-drawing one):

* `p4` (channel `4`, after the prefix phase): the state becomes `f :: C`, `C` the prefix read;
* `fA` (channels `1, 2, 3`, after the prefix phase): the flag "`|C| ≤ K`" on view `29` and, if
  raised, the query `frame (take J C) ++ 1^lim` on view `36`;
* `fC` (after the query phase): the answer is the host's answer (view `37`); optionally the
  state's first bit is set;
* `pre0` (channel `0`, before the simulator machine): `ℓ` fair coins `c` (view `3`) and the
  machine's input `frame pw ++ take N (drop F x) ++ frame c` (view `40`), `x` the stored input;
* `post0` (after the machine, output `W` on view `41`): unless the flag is set, the answer
  `take (2w+1) W ++ frame c ++ take (2S+2) (drop (2w+1) W)` — for `W = encodeTuple [U, Z]` with
  `|U| = w`, `|Z| ≤ S + 1/2`, this is `encodeTuple [U, c, Z]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

/-! ### Channel 4: store the prefix -/

/-- **Channel `4`**: the state `f :: x` (view `2`) becomes `f :: C` (`C` on view `39`). -/
def p4 (N : ℕ) : Prog 42 :=
  .prim (.copy 3 2) ⨾ .prim (.clear 2) ⨾ .prim (.snocHead 2 3) ⨾ NumberKit.moveN 2 39 N ⨾
    keepP [2]

theorem run_p4 (N : ℕ) (f : Bool) (x C : List Bool) (hC : C.length ≤ N) :
    run (p4 N) (Function.update (lv [] (f :: x)) 39 C) = lv [] (f :: C) := by
  simp only [p4, run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_moveN (show (2 : Fin 42) ≠ 39 by decide)]
  funext i
  rw [run_keepP]
  by_cases hi : i = 2
  · subst hi
    simp [Function.update_apply, lv, List.take_of_length_le hC]
  · have : i ∉ ([2] : List (Fin 42)) := by simpa using hi
    rw [if_neg this]
    simp [lv, hi]

theorem lf_p4 (N : ℕ) : (p4 N).LoopFree :=
  ⟨trivial, trivial, trivial, lf_moveN _ _ _, lf_keepP _⟩

theorem cf_p4 (N : ℕ) : (p4 N).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_moveN42 _ _ _)
    (cf_keepP _))))

/-! ### Channels 1, 2, 3: stage A -/

/-- The flag of stage A: the prefix has at most `K` bits. -/
def gF (K : ℕ) (C : List Bool) : Bool := decide (C.length ≤ K)

/-- **Stage A of the forwarding channels**: the flag `|C| ≤ K` on view `29` and, if it is raised,
`frame (take J C) ++ 1^lim` on view `36`; only the state, the flag and the query are kept. -/
def fA (K J lim N : ℕ) : Prog 42 :=
  .prim (.copy 3 39) ⨾ NumberKit.dropN 3 K ⨾ .ifBlank 3 (.prim (.snoc 29 true)) (Prog.nop 29) ⨾
    .ifBit 29 (.prim (.clear 3) ⨾ .prim (.copy 4 39) ⨾ NumberKit.moveN 3 4 J ⨾ frmN 36 3 N ⨾
      NumberKit.emitW 36 (List.replicate lim true)) (Prog.nop 29) ⨾
    keepP [2, 29, 36]

/-- The view after stage A. -/
def vF (K J lim : ℕ) (st C : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 29 then EtMM.flagW (gF K C)
    else if i = 36 then (if gF K C then MultiTapeTM.frame (C.take J) ++ List.replicate lim true
      else []) else []

theorem run_fA (K J lim N : ℕ) (st C : List Bool) (hJ : J ≤ N) :
    run (fA K J lim N) (Function.update (lv [] st) 39 C) = vF K J lim st C := by
  set v₀ := Function.update (lv [] st) 39 C with hv₀
  have e3 : v₀ 3 = [] := by simp [hv₀, lv]
  have e29 : v₀ 29 = [] := by simp [hv₀, lv]
  have e36 : v₀ 36 = [] := by simp [hv₀, lv]
  have e39 : v₀ 39 = C := by simp [hv₀]
  set s1 := run (.prim (.copy 3 39) ⨾ NumberKit.dropN 3 K) v₀ with hs1
  have hs1e : s1 = Function.update v₀ 3 (C.drop K) := by
    rw [hs1, run_seq, run_prim, NumberKit.run_dropN]
    simp [Prim.apply, e39]
  have hrest : run (fA K J lim N) v₀ = run (.ifBlank 3 (.prim (.snoc 29 true)) (Prog.nop 29) ⨾
      .ifBit 29 (.prim (.clear 3) ⨾ .prim (.copy 4 39) ⨾ NumberKit.moveN 3 4 J ⨾ frmN 36 3 N ⨾
        NumberKit.emitW 36 (List.replicate lim true)) (Prog.nop 29) ⨾ keepP [2, 29, 36]) s1 := by
    simp only [fA, run_seq, hs1]
  rw [hrest, run_seq, run_seq]
  have hg : (C.drop K = []) = (gF K C = true) := by
    simp [gF, List.drop_eq_nil_iff]
  by_cases hgK : gF K C = true
  · have hd0 : C.drop K = [] := by rw [hg]; exact hgK
    rw [run_ifBlank, if_pos (by rw [hs1e]; simpa using hd0), run_prim]
    simp only [Prim.apply]
    rw [run_ifBit, if_pos (by simp [hs1e, e29, hd])]
    simp only [run_seq, run_prim, Prim.apply]
    rw [NumberKit.run_moveN (show (3 : Fin 42) ≠ 4 by decide)]
    rw [run_frmN (o := 36) (a := 3) (by decide) N _ (by
      simp [Function.update_apply]; omega)]
    rw [NumberKit.run_emitW]
    funext i
    rw [run_keepP]
    by_cases hi : i ∈ ([2, 29, 36] : List (Fin 42))
    · rw [if_pos hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [vF, hgK, hs1e, hv₀, lv, Function.update_apply, EtMM.flagW]
    · rw [if_neg hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [vF, hi.1, hi.2.1, hi.2.2]
  · have hd0 : C.drop K ≠ [] := fun h => hgK (hg ▸ h)
    have hgf : gF K C = false := by simpa using hgK
    rw [run_ifBlank, if_neg (by rw [hs1e]; simpa using hd0), run_nop]
    rw [run_ifBit, if_neg (by simp [hs1e, e29, hd]), run_nop]
    funext i
    rw [run_keepP]
    by_cases hi : i ∈ ([2, 29, 36] : List (Fin 42))
    · rw [if_pos hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [vF, hgf, hs1e, hv₀, lv, Function.update_apply, EtMM.flagW]
    · rw [if_neg hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [vF, hi.1, hi.2.1, hi.2.2]

theorem cf_dropN42 (x : Fin 42) : ∀ n, (NumberKit.dropN x n).CoinFree
  | 0 => rfl
  | n + 1 => cf_seq2 (cf_prim' _) (cf_dropN42 x n)

theorem lf_fA (K J lim N : ℕ) : (fA K J lim N).LoopFree :=
  ⟨trivial, DHM.lf_dropN _ _, ⟨trivial, lf_nop' _⟩,
    ⟨⟨trivial, trivial, lf_moveN _ _ _, lf_frmN _ _ _, DHM.lf_emitW _ _⟩, lf_nop' _⟩, lf_keepP _⟩

theorem cf_fA (K J lim N : ℕ) : (fA K J lim N).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_dropN42 _ _) (cf_seq2 (cf_ifBlank' (cf_prim' _) (cf_nop' _))
    (cf_seq2 (cf_ifBit' (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_moveN42 _ _ _)
      (cf_seq2 (cf_frmN _ _ _) (cf_emitW42 _ _))))) (cf_nop' _)) (cf_keepP _))))

/-! ### Channels 1, 2, 3: stage C -/

/-- Set the first bit of the state. -/
def setF : Prog 42 := .prim (.tail 2) ⨾ .prim (.cons 2 true)

/-- **Stage C**: the answer is the host's answer (view `37`); with `sf`, the state's first bit is
set; only the answer and the state are kept. -/
def fC (sf : Bool) : Prog 42 :=
  (if sf then setF else Prog.nop 2) ⨾ .prim (.copy 1 37) ⨾ keepP [1, 2]

/-- The state after stage C. -/
def stC (sf : Bool) (st : List Bool) : List Bool := if sf then true :: st.tail else st

theorem run_fC (sf : Bool) (v : Store 42) (st R : List Bool) (h2 : v 2 = st) (h37 : v 37 = R) :
    run (fC sf) v = lv R (stC sf st) := by
  have hs : run (if sf then setF else Prog.nop 2) v = Function.update v 2 (stC sf st) := by
    cases sf
    · simp [stC, h2]
    · simp [setF, stC, run_seq, run_prim, Prim.apply, h2]
  simp only [fC, run_seq]
  rw [hs, run_prim]
  funext i
  rw [run_keepP]
  by_cases hi : i ∈ ([1, 2] : List (Fin 42))
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Prim.apply, Function.update_apply, lv, h37]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [lv, hi.1, hi.2]

theorem lf_fC (sf : Bool) : (fC sf).LoopFree := by
  refine ⟨?_, trivial, lf_keepP _⟩
  cases sf
  · exact lf_nop' _
  · exact ⟨trivial, trivial⟩

theorem cf_fC (sf : Bool) : (fC sf).CoinFree := by
  refine cf_seq2 ?_ (cf_seq2 (cf_prim' _) (cf_keepP _))
  cases sf
  · exact cf_nop' _
  · exact cf_seq2 (cf_prim' _) (cf_prim' _)

/-! ### Channel 0: the simulator's input -/

section Pre

variable (ℓ F N : ℕ) (pw : List Bool)

/-- The program after the coins. -/
def rest0 : Prog 42 :=
  .prim (.clear 4) ⨾ NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾ .prim (.copy 5 2) ⨾
    .prim (.tail 5) ⨾ NumberKit.dropN 5 F ⨾ NumberKit.moveN 40 5 N ⨾ .prim (.copy 6 3) ⨾
    frmN 40 6 N ⨾ keepP [2, 3, 40]

/-- **The input program of channel `0`**: `ℓ` fair coins `c` on view `3`, the machine's input
`frame pw ++ take N (drop F x) ++ frame c` on view `40` (`f :: x` the state). -/
def pre0 : Prog 42 :=
  NumberKit.emitW 4 (List.replicate ℓ false) ⨾ (coinsAt 3 4 5 6 ⨾ rest0 F N pw)

/-- The machine's input. -/
def inp (x c : List Bool) : List Bool :=
  MultiTapeTM.frame pw ++ (x.drop F).take N ++ MultiTapeTM.frame c

/-- The view after the input program. -/
def v0 (st c : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 3 then c else if i = 40 then inp F N pw st.tail c else []

theorem run_rest0 (st c : List Bool) (hc : c.length ≤ N) :
    run (rest0 F N pw) (Function.update (Function.update (lv [] st) 4
      (List.replicate ℓ false)) 3 c) = v0 F N pw st c := by
  simp only [rest0, run_seq, run_prim, Prim.apply, NumberKit.run_emitW, NumberKit.run_dropN]
  rw [NumberKit.run_moveN (show (40 : Fin 42) ≠ 5 by decide)]
  rw [run_frmN (o := 40) (a := 6) (by decide) N _ (by simp [Function.update_apply]; exact hc)]
  funext i
  rw [run_keepP]
  by_cases hi : i ∈ ([2, 3, 40] : List (Fin 42))
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [v0, inp, Function.update_apply, lv]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [v0, hi.1, hi.2.1, hi.2.2]

theorem cf_rest0 : (rest0 F N pw).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_emitW42 _ _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _)
    (cf_seq2 (cf_dropN42 _ _) (cf_seq2 (cf_moveN42 _ _ _) (cf_seq2 (cf_prim' _)
      (cf_seq2 (cf_frmN _ _ _) (cf_keepP _))))))))

theorem lf_rest0 : (rest0 F N pw).LoopFree :=
  ⟨trivial, DHM.lf_emitW _ _, trivial, trivial, DHM.lf_dropN _ _, lf_moveN _ _ _, trivial,
    lf_frmN _ _ _, lf_keepP _⟩

theorem wf_pre0 : (pre0 ℓ F N pw).WF :=
  ⟨lfw _ (DHM.lf_emitW _ _), wf_coinsAt 3 4 5 6 (by decide) (by decide), lfw _ (lf_rest0 F N pw)⟩

/-- **The law of the input program.** -/
theorem law_pre0 (st : List Bool) (hℓ : ℓ ≤ N) :
    Prog.law (pre0 ℓ F N pw) (lv [] st) = (uniformWord ℓ).map fun c => v0 F N pw st c := by
  rw [pre0, Prog.law_seq_pure (law_cf _ (cf_emitW42 _ _) _), NumberKit.run_emitW, Prog.law_seq,
    law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [lv]) (by simp [lv])]
  simp only [Function.update_self, show lv [] st 4 = [] by simp [lv], List.nil_append,
    List.length_replicate, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have hlen : c.length = ℓ := BitString.length_of_mem_support_uniformList hc
  simp only [Function.comp_apply]
  rw [law_cf _ (cf_rest0 F N pw), run_rest0 ℓ F N pw st c (by omega)]

end Pre

/-! ### Channel 0: the answer -/

section Post

variable (w S N : ℕ)

/-- The answer of channel `0` from the coins `c` and the machine's output `W`. -/
def ansF (c W : List Bool) : List Bool :=
  W.take (2 * w + 1) ++ MultiTapeTM.frame c ++ (W.drop (2 * w + 1)).take (2 * S + 2)

/-- **The answer program of channel `0`**: unless the flag (first bit of view `2`) is set, the
answer `ansF c W` (`c` on view `3`, `W` on view `41`); only the answer and the state are kept. -/
def post0 : Prog 42 :=
  .ifBit 2 (Prog.nop 1) (NumberKit.moveN 1 41 (2 * w + 1) ⨾ .prim (.copy 7 3) ⨾ frmN 1 7 N ⨾
    NumberKit.moveN 1 41 (2 * S + 2)) ⨾ keepP [1, 2]

theorem run_post0 (v : Store 42) (st c W : List Bool) (h1 : v 1 = []) (h2 : v 2 = st)
    (h3 : v 3 = c) (h7 : v 7 = []) (h41 : v 41 = W) (hc : c.length ≤ N) :
    run (post0 w S N) v = lv (if hd st then [] else ansF w S c W) st := by
  simp only [post0, run_seq]
  by_cases hf : hd st = true
  · rw [run_ifBit, if_pos (by rw [h2]; exact hf), run_nop, if_pos hf]
    funext i
    rw [run_keepP]
    by_cases hi : i ∈ ([1, 2] : List (Fin 42))
    · rw [if_pos hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp [lv, h1, h2]
    · rw [if_neg hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [lv, hi.1, hi.2]
  · rw [run_ifBit, if_neg (by rw [h2]; exact hf), if_neg hf]
    simp only [run_seq, run_prim, Prim.apply]
    rw [NumberKit.run_moveN (show (1 : Fin 42) ≠ 41 by decide) (2 * w + 1)]
    rw [run_frmN (o := 1) (a := 7) (by decide) N _ (by simp [Function.update_apply, h3]; omega)]
    rw [NumberKit.run_moveN (show (1 : Fin 42) ≠ 41 by decide) (2 * S + 2)]
    funext i
    rw [run_keepP]
    by_cases hi : i ∈ ([1, 2] : List (Fin 42))
    · rw [if_pos hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp [lv, ansF, Function.update_apply, h1, h2, h3, h41]
    · rw [if_neg hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [lv, hi.1, hi.2]

theorem lf_post0 : (post0 w S N).LoopFree :=
  ⟨⟨lf_nop' _, lf_moveN _ _ _, trivial, lf_frmN _ _ _, lf_moveN _ _ _⟩, lf_keepP _⟩

theorem cf_post0 : (post0 w S N).CoinFree :=
  cf_seq2 (cf_ifBit' (cf_nop' _) (cf_seq2 (cf_moveN42 _ _ _) (cf_seq2 (cf_prim' _)
    (cf_seq2 (cf_frmN _ _ _) (cf_moveN42 _ _ _))))) (cf_keepP _)

theorem length_ansF_le (c W : List Bool) :
    (ansF w S c W).length ≤ 2 * w + 2 * S + 2 * c.length + 4 := by
  simp only [ansF, List.length_append, Prog.length_frame]
  have := List.length_take_le (2 * w + 1) W
  have := List.length_take_le (2 * S + 2) (W.drop (2 * w + 1))
  omega

/-- **The answer on a well-formed output**: `ansF c (encodeTuple [U, Z]) = encodeTuple [U, c, Z]`
when `|U| = w` and `|Z| ≤ S`. -/
theorem ansF_pair (c U Z : List Bool) (hU : U.length = w) (hZ : Z.length ≤ S) :
    ansF w S c (encodeTuple [U, Z]) = encodeTuple [U, c, Z] := by
  have hfU : (MultiTapeTM.frame U).length = 2 * w + 1 := by rw [Prog.length_frame, hU]
  have hfZ : (MultiTapeTM.frame Z).length ≤ 2 * S + 2 := by rw [Prog.length_frame]; omega
  simp only [ansF, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_nil]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_of_length_le hfZ, List.append_assoc]

end Post

end Foundations.SchnorrIDR
