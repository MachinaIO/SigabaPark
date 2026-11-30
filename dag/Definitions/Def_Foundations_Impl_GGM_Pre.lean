import Definitions.Def_Foundations_Impl_GGM_RedEnc
import SigabaNeoStd.Machines.Prog.Lookup
import SigabaNeoStd.Machines.Prog.CoinLoop

/-!
# The preparation machines of the GGM reduction (`GGM.PreSpec`)

The PRG adversary of Theorem 4.10 (`Def_Foundations_Impl_GGM_RedKits`) starts with a preparation
machine `Pre t₂`: on the PRG challenge `encodeTuple [pw, r]` it draws `ω ← {0, …, 2^{t₁} − 1}` and
`i ← {0, …, 2^{t₂} − 1}` with fair coins and outputs the encoded initial state
`encRSt (init ω i r 2^{t₂}) = ⟨1^ω, 1^i, r, 1^{2^{t₂}}, ⟨⟩⟩` (`Def_Foundations_Impl_GGM_RedEnc`).

`preProg p t₁ t₂ : XProg 8` (tapes: `0` input, `1` the word `r`, `2` counter, `3` flag / coin,
`4`, `5` the coins, `6` template, `7` output):

1. two frame readers `unfrP`: `pw` (then discarded) and `r` onto tape `1`;
2. `coinPart`: `t₁` fair coins onto tape `4`, `t₂` onto tape `5` (`coinsAt`, templates `1^{t₁}`,
   `1^{t₂}`);
3. `uniAux`: the coins `u` (least significant first) become the unary frame `1^{2 val u}` on the
   output, bit `k` appending `2 · 2^k` ones (a straight-line program of `O(2^{t})` primitives),
   then the frame end `0`;
4. `frP` frames `r`, `appendP` appends `frame r` (of `2 |r| + 1` bits), then `1^{2 · 2^{t₂}} 0` and
   the empty frame `0`.

`run_preM`: the law of `PreSpec` (`LamportR.bind_coins`: `t` fair coins give `val u mod 2^t`, with
`val u < 2^t`). The cost (`cost_preM_le`) is polynomial in `2^{t₂}`: the program has `O(2^{t₂})`
primitives, each sweeping words of `O(2^{t₂})` bits.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGMPre

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.GGM

/-! ### The program -/

/-- Tapes `0` (source), `1` (destination), `2` (counter), `3` (flag) of the frame reader. -/
def eK : Fin 4 ↪ Fin 8 := ⟨![0, 1, 2, 3], by decide⟩

/-- Tapes `1` (word), `2` (counter), `3` (scratch) of the framer. -/
def eF : Fin 3 ↪ Fin 8 := ⟨![1, 2, 3], by decide⟩

/-- **Unary conversion**: the bits of tape `src` (bit `j` of weight `2^{k + j}`) become
`2 · 2^{k + j}` ones each on the output tape `7`. -/
def uniAux (src : Fin 8) : ℕ → ℕ → Prog 8
  | _, 0 => Prog.nop 7
  | k, m + 1 => .seq (.prim (.pop src 3)) (.seq (.ifBit 3 (Prog.snocN 7 true (2 * 2 ^ k))
      (Prog.nop 7)) (.seq (.prim (.clear 3)) (uniAux src (k + 1) m)))

/-- The coins: `t₁` on tape `4`, `t₂` on tape `5`. -/
def coinPart (t1 t2 : ℕ) : Prog 8 :=
  .seq (Prog.putW 6 (List.replicate t1 true)) (.seq (Prog.coinsAt 4 6 2 3)
    (.seq (Prog.putW 6 (List.replicate t2 true)) (.seq (Prog.coinsAt 5 6 2 3) (.prim (.clear 6)))))

/-- The first two frames of the output: `1^{2ω} 0 1^{2i} 0`. -/
def outPart1 (t1 t2 : ℕ) : Prog 8 :=
  .seq (uniAux 4 0 t1) (.seq (.prim (.snoc 7 false)) (.seq (uniAux 5 0 t2) (.prim (.snoc 7 false))))

/-- The rest of the output: `frame r`, `1^{2N} 0`, `0`. -/
def outPart2 (p : PRG.Params) (t2 : ℕ) : Prog 8 :=
  .seq (Prog.appendP 7 1 (2 * p.outLen + 1)) (.seq (Prog.snocN 7 true (2 * 2 ^ t2))
    (.seq (.prim (.snoc 7 false)) (.prim (.snoc 7 false))))

/-- **The preparation program.** -/
def preProg (p : PRG.Params) (t1 t2 : ℕ) : XProg 8 :=
  .seq (.frame eK (.prog Prog.unfrP)) <|
  .seq (.prog (.prim (.clear 1))) <|
  .seq (.frame eK (.prog Prog.unfrP)) <|
  .seq (.prog (coinPart t1 t2)) <|
  .seq (.prog (outPart1 t1 t2)) <|
  .seq (.frame eF (.prog Prog.frP)) <|
  .prog (outPart2 p t2)

/-! ### Semantics of the parts -/

theorem frame_rep (m : ℕ) :
    MultiTapeTM.frame (List.replicate m true) = List.replicate (2 * m) true ++ [false] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Tape.Prog.frame_cons, ih,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp [List.replicate_succ]

theorem run_uniAux (src : Fin 8) (hs3 : src ≠ 3) (hs7 : src ≠ 7) :
    ∀ (m k : ℕ) (u : List Bool) (s : Store 8), s src = u → u.length = m → s 3 = [] →
      Prog.run (uniAux src k m) s =
        Function.update (Function.update s src []) 7
          (s 7 ++ List.replicate (2 * (2 ^ k * SigabaNeo.Lattices.Algo.val u)) true)
  | 0, k, u, s, hu, hl, h3 => by
    have : u = [] := List.length_eq_zero_iff.mp hl
    subst this
    funext j
    simp only [uniAux, Prog.nop, Prog.run_prim, Prim.apply, Function.update_apply]
    by_cases hj7 : j = 7
    · subst hj7; simp [Ne.symm hs7]
    · by_cases hjs : j = src
      · subst hjs; simp [hj7, hu]
      · simp [hj7, hjs]
  | m + 1, k, u, s, hu, hl, h3 => by
    obtain ⟨b, u', rfl⟩ : ∃ b u', u = b :: u' := by
      cases u with
      | nil => simp at hl
      | cons b u' => exact ⟨b, u', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [uniAux, Prog.run_seq, Prog.run_prim, Prog.run_ifBit]
    set s1 := Prim.apply (.pop src 3) s with hs1
    have e1 : s1 3 = [b] := by simp [hs1, Prim.apply, Function.update_apply, hu]
    have e1s : s1 src = u' := by simp [hs1, Prim.apply, Function.update_apply, hu, hs3]
    set s2 := (if hd (s1 3) = true then Prog.run (Prog.snocN 7 true (2 * 2 ^ k)) s1
      else Prog.run (Prog.nop 7) s1) with hs2
    have e2 : s2 = Function.update s1 7 (s1 7 ++ List.replicate (if b then 2 * 2 ^ k else 0) true) := by
      rw [hs2, e1]
      cases b
      · simp only [hd_cons, Bool.false_eq_true, ite_false, Prog.nop, Prog.run_prim, Prim.apply,
          List.replicate_zero, List.append_nil]
        try (funext j; simp [Function.update_apply])
      · simp only [hd_cons, ite_true, Prog.run_snocN]
    set s3 := Prim.apply (.clear 3) s2 with hs3'
    have h33 : s3 3 = [] := by simp [hs3', Prim.apply]
    have h3s : s3 src = u' := by
      simp [hs3', Prim.apply, Function.update_apply, e2, hs3, hs7, e1s]
    rw [run_uniAux src hs3 hs7 m (k + 1) u' s3 h3s hl h33]
    funext j
    simp only [Function.update_apply]
    by_cases hj7 : j = 7
    · subst hj7
      simp only [if_true, hs3', e2, Prim.apply, Function.update_apply, hs1]
      simp [Ne.symm hs7, show (7 : Fin 8) ≠ 3 by decide, List.append_assoc,
        List.replicate_append_replicate, SigabaNeo.Lattices.Algo.val_cons]
      congr 1
      cases b <;> simp [pow_succ] <;> ring
    · by_cases hjs : j = src
      · subst hjs; simp [hj7]
      · simp only [hj7, hjs, if_false, hs3', e2, Prim.apply, Function.update_apply, hs1]
        by_cases hj3 : j = 3
        · subst hj3; simp [h3]
        · simp [hj3, hj7, hjs]

/-- The output part on a store with the coins `l₁`, `l₂` and the word `r`. -/
theorem run_outParts (p : PRG.Params) (t1 t2 : ℕ) (s : Store 8) (l1 l2 r : List Bool)
    (h1 : s 1 = r) (h2 : s 2 = []) (h3 : s 3 = []) (h4 : s 4 = l1) (h5 : s 5 = l2) (h7 : s 7 = [])
    (hl1 : l1.length = t1) (hl2 : l2.length = t2) (hr : r.length = p.outLen) :
    Prog.run (outPart2 p t2)
        (Prog.run (Prog.map eF Prog.frP) (Prog.run (outPart1 t1 t2) s)) 7 =
      encRSt (init (SigabaNeo.Lattices.Algo.val l1) (SigabaNeo.Lattices.Algo.val l2) r (2 ^ t2)) := by
  -- the unary frames
  simp only [outPart1, Prog.run_seq, Prog.run_prim]
  rw [run_uniAux 4 (by decide) (by decide) t1 0 l1 s h4 hl1 h3]
  set sa := Prim.apply (.snoc 7 false) (Function.update (Function.update s 4 []) 7
    (s 7 ++ List.replicate (2 * (2 ^ 0 * SigabaNeo.Lattices.Algo.val l1)) true)) with hsa
  have ha5 : sa 5 = l2 := by simp [hsa, Prim.apply, Function.update_apply, h5]
  have ha3 : sa 3 = [] := by simp [hsa, Prim.apply, Function.update_apply, h3]
  rw [run_uniAux 5 (by decide) (by decide) t2 0 l2 sa ha5 hl2 ha3]
  set sb := Prim.apply (.snoc 7 false) (Function.update (Function.update sa 5 []) 7
    (sa 7 ++ List.replicate (2 * (2 ^ 0 * SigabaNeo.Lattices.Algo.val l2)) true)) with hsb
  have hb1 : sb 1 = r := by simp [hsb, hsa, Prim.apply, Function.update_apply, h1]
  have hb3 : sb 3 = [] := by simp [hsb, hsa, Prim.apply, Function.update_apply, h3]
  have hb7 : sb 7 = List.replicate (2 * SigabaNeo.Lattices.Algo.val l1) true ++ [false] ++
      List.replicate (2 * SigabaNeo.Lattices.Algo.val l2) true ++ [false] := by
    simp [hsb, hsa, Prim.apply, Function.update_apply, h7]
  -- frame `r`
  have hF : Function.Injective (eF : Fin 3 → Fin 8) := eF.injective
  rw [Kit.run_map_frP hF sb (by show sb 3 = []; exact hb3)]
  set sc := Function.update (Function.update sb (eF 0) (MultiTapeTM.frame (sb (eF 0)))) (eF 1) []
    with hsc
  have hc1 : sc 1 = MultiTapeTM.frame r := by
    simp [hsc, Function.update_apply, show eF 0 = 1 from rfl, show eF 1 = 2 from rfl, hb1]
  have hc7 : sc 7 = sb 7 := by
    simp [hsc, Function.update_apply, show eF 0 = 1 from rfl, show eF 1 = 2 from rfl]
  -- the rest
  simp only [outPart2, Prog.run_seq, Prog.run_prim]
  rw [Prog.run_appendP (by decide), Prog.run_snocN]
  simp only [Prim.apply, Function.update_apply, if_true, ite_true]
  simp only [show (7 : Fin 8) ≠ 1 by decide, if_false, ite_false, hc7, hc1, hb7]
  rw [List.take_of_length_le (by rw [Tape.Prog.length_frame, hr])]
  simp only [encRSt, init, List.map_nil]
  simp only [Tape.Prog.encodeTuple_cons, Tape.Prog.encodeTuple_nil, frame_rep, Tape.Prog.frame_nil]
  simp [List.append_assoc]

/-- The store after the frame readers: `r` on tape `1`, every other tape blank. -/
def sA (r : List Bool) : Store 8 := Function.update (fun _ => []) 1 r

theorem run_front (pw r : List Bool) :
    Prog.run (Prog.map eK Prog.unfrP)
        (Prim.apply (.clear 1) (Prog.run (Prog.map eK Prog.unfrP)
          (inputStore 0 (encodeTuple [pw, r])))) = sA r := by
  have hK : Function.Injective (eK : Fin 4 → Fin 8) := eK.injective
  have eK0 : eK 0 = 0 := rfl
  have eK1 : eK 1 = 1 := rfl
  have eK2 : eK 2 = 2 := rfl
  have eK3 : eK 3 = 3 := rfl
  set s0 := inputStore (0 : Fin 8) (encodeTuple [pw, r]) with hs0
  have r1 := Kit.run_map_unfrP hK s0 pw (encodeTuple [r])
    (by rw [eK0, hs0, inputStore]; simp [Tape.Prog.encodeTuple_cons])
    (by rw [eK3, hs0, inputStore]; simp)
  rw [r1, eK0, eK1, eK2]
  set s1 := Prim.apply (.clear 1) (Function.update (Function.update (Function.update s0 0
    (encodeTuple [r])) 1 (s0 1 ++ pw)) 2 []) with hs1
  have r2 := Kit.run_map_unfrP hK s1 r []
    (by rw [eK0, hs1]; simp [Prim.apply, Tape.Prog.encodeTuple_single])
    (by rw [eK3, hs1, hs0, inputStore]; simp [Prim.apply])
  rw [r2, eK0, eK1, eK2]
  funext j
  fin_cases j <;> simp [sA, hs1, hs0, inputStore, Prim.apply, Function.update_apply]

/-- The store after the coins. -/
def sC (t1 t2 : ℕ) (r l1 l2 : List Bool) : Store 8 :=
  Function.update (Function.update (Function.update (Function.update (Function.update (sA r) 6
    (List.replicate t1 true)) 4 l1) 6 (List.replicate t2 true)) 5 l2) 6 []

theorem law_coinPart (t1 t2 : ℕ) (r : List Bool) :
    (coinPart t1 t2).law (sA r) =
      (BitString.uniformList t1).bind fun l1 =>
        (BitString.uniformList t2).map fun l2 => sC t1 t2 r l1 l2 := by
  unfold coinPart
  rw [Prog.law_seq, Prog.law_eq_run_of_coinFree _ (Prog.coinFree_putW _ _), PMF.pure_bind,
    Prog.run_putW, Prog.law_seq,
    Prog.law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [sA, Function.update_apply]) (by simp [sA, Function.update_apply])]
  simp only [Function.update_self, List.length_replicate, PMF.bind_map]
  congr 1
  funext l1
  simp only [Function.comp_apply]
  rw [Prog.law_seq, Prog.law_eq_run_of_coinFree _ (Prog.coinFree_putW _ _), PMF.pure_bind,
    Prog.run_putW, Prog.law_seq,
    Prog.law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [sA, Function.update_apply]) (by simp [sA, Function.update_apply])]
  simp only [Function.update_self, List.length_replicate, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1

theorem coinFree_uniAux (src : Fin 8) : ∀ k m, (uniAux src k m).CoinFree
  | _, 0 => rfl
  | k, m + 1 => by
    simp only [Prog.CoinFree, uniAux, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨trivial, ⟨Prog.coinFree_snocN _ _ _, rfl⟩, trivial, coinFree_uniAux src (k + 1) m⟩

theorem wf_uniAux (src : Fin 8) : ∀ k m, (uniAux src k m).WF
  | _, 0 => trivial
  | k, m + 1 => ⟨trivial, ⟨Prog.wf_snocN _ _ _, trivial⟩, trivial, wf_uniAux src (k + 1) m⟩

/-- The output block. -/
def outX (p : PRG.Params) (t1 t2 : ℕ) : XProg 8 :=
  .seq (.prog (outPart1 t1 t2)) (.seq (.frame eF (.prog Prog.frP)) (.prog (outPart2 p t2)))

theorem coinFree_outX (p : PRG.Params) (t1 t2 : ℕ) : (outX p t1 t2).CoinFree := by
  simp only [XProg.CoinFree, outX, XProg.coinFreeB, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [outPart1, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨coinFree_uniAux _ _ _, trivial, coinFree_uniAux _ _ _, trivial⟩
  · exact Prog.coinFree_frP
  · simp only [outPart2, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨Prog.coinFree_appendP _ _ _, Prog.coinFree_snocN _ _ _, trivial, trivial⟩

theorem preProg_eq (p : PRG.Params) (t1 t2 : ℕ) :
    preProg p t1 t2 = .seq (.frame eK (.prog Prog.unfrP)) (.seq (.prog (.prim (.clear 1)))
      (.seq (.frame eK (.prog Prog.unfrP)) (.seq (.prog (coinPart t1 t2)) (outX p t1 t2)))) := rfl

/-- **The law of the preparation program** on the output tape. -/
theorem law_preProg (p : PRG.Params) (t1 t2 : ℕ) (r : List Bool) (hr : r.length = p.outLen) :
    ((preProg p t1 t2).law (inputStore 0 (PRG.challengeWord p r))).map (fun s => s 7) =
      (BitString.uniformList t1).bind fun l1 => (BitString.uniformList t2).bind fun l2 =>
        PMF.pure (encRSt (init (SigabaNeo.Lattices.Algo.val l1)
          (SigabaNeo.Lattices.Algo.val l2) r (2 ^ t2))) := by
  have c1 : (XProg.frame eK (XProg.prog Prog.unfrP)).CoinFree := rfl
  have c2 : (XProg.prog (Prog.prim (Prim.clear (1 : Fin 8)))).CoinFree := rfl
  rw [preProg_eq, XProg.law_seq, Kit.law_eq_run_flat_of_coinFree _ c1, PMF.pure_bind,
    XProg.law_seq, Kit.law_eq_run_flat_of_coinFree _ c2, PMF.pure_bind,
    XProg.law_seq, Kit.law_eq_run_flat_of_coinFree _ c1, PMF.pure_bind,
    XProg.law_seq, XProg.law_prog]
  have hf : Prog.run (XProg.flat (.frame eK (.prog Prog.unfrP)))
      (Prog.run (XProg.flat (.prog (.prim (.clear 1))))
        (Prog.run (XProg.flat (.frame eK (.prog Prog.unfrP)))
          (inputStore 0 (PRG.challengeWord p r)))) = sA r := run_front _ r
  rw [hf, law_coinPart, PMF.bind_bind, PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro l1 hl1
  rw [PMF.bind_map, PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro l2 hl2
  simp only [Function.comp_apply]
  rw [Kit.law_eq_run_flat_of_coinFree _ (coinFree_outX p t1 t2), PMF.pure_map]
  congr 1
  exact run_outParts p t1 t2 _ l1 l2 r (by simp [sC, sA, Function.update_apply])
    (by simp [sC, sA, Function.update_apply]) (by simp [sC, sA, Function.update_apply])
    (by simp [sC, sA, Function.update_apply]) (by simp [sC, sA, Function.update_apply])
    (by simp [sC, sA, Function.update_apply])
    (BitString.length_of_mem_support_uniformList hl1)
    (BitString.length_of_mem_support_uniformList hl2) hr

/-! ### Bounds -/

theorem pcount_snocN (o : Fin 8) (b : Bool) : ∀ n, Prog.pcount (Prog.snocN o b n) = n + 1
  | 0 => rfl
  | n + 1 => by simp [Prog.snocN, Prog.pcount, pcount_snocN o b n]

theorem loopFree_snocN (o : Fin 8) (b : Bool) : ∀ n, (Prog.snocN o b n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨loopFree_snocN o b n, trivial⟩

theorem loopFree_uniAux (src : Fin 8) : ∀ k m, (uniAux src k m).LoopFree
  | _, 0 => trivial
  | k, m + 1 => ⟨trivial, ⟨loopFree_snocN _ _ _, trivial⟩, trivial, loopFree_uniAux src (k + 1) m⟩

theorem pcount_uniAux (src : Fin 8) : ∀ m k,
    Prog.pcount (uniAux src k m) + 2 * 2 ^ k ≤ 2 * 2 ^ (k + m) + 5 * m + 1
  | 0, k => by simp [uniAux, Prog.nop, Prog.pcount]; omega
  | m + 1, k => by
    have ih := pcount_uniAux src m (k + 1)
    simp only [uniAux, Prog.pcount, pcount_snocN, Prog.nop] at ih ⊢
    rw [show k + 1 + m = k + (m + 1) by ring, pow_succ] at ih
    omega

/-- A loop-free program from its number of primitives. -/
theorem ubp_lf (q : Prog 8) (hq : q.LoopFree) (M : ℕ) :
    Prog.UBP q M (Prog.pcount q * (2 * (M + Prog.pcount q) + 5)) (M + Prog.pcount q) :=
  fun ℓ hℓ => ⟨Prog.timeBoundT_le_pcount q hq ℓ hℓ, Prog.lenBoundT_le_pcount q hq ℓ hℓ⟩

theorem ubp_coinsAt (r t c b : Fin 8) (M : ℕ) :
    Prog.UBP (Prog.coinsAt r t c b) M (23 * (M + 1) ^ 2) (2 * M) :=
  (Prog.ubp_global _ M).mono (Prog.timeBound_coinsAt_le r t c b M)
    (Prog.lenBound_coinsAt_le r t c b M)

/-- The input length: `|encodeTuple [pw, r]|` for `|r| = outLen`. -/
def inLenP (p : PRG.Params) : ℕ := 2 * (PRG.paramsWord p).length + 2 * p.outLen + 2

theorem length_challengeWord' (p : PRG.Params) (r : List Bool) (hr : r.length = p.outLen) :
    (PRG.challengeWord p r).length = inLenP p := by
  rw [StreamCipher.length_challengeWord, hr, inLenP]

/-- The clock of the preparation machine. -/
noncomputable def preClock (p : PRG.Params) (t1 t2 : ℕ) : ℕ :=
  XProg.totalTimeT (preProg p t1 t2) 0 7 (inLenP p)

/-- **The preparation machine.** -/
noncomputable def preM (p : PRG.Params) (t1 t2 : ℕ) : Machine :=
  Kit.machineC (preProg p t1 t2) 0 7 (preClock p t1 t2)

theorem wf_preProg (p : PRG.Params) (t1 t2 : ℕ) : (preProg p t1 t2).WF := by
  refine ⟨Prog.wf_unfrP, trivial, Prog.wf_unfrP, ?_, ?_, Prog.wf_frP, ?_⟩
  · exact ⟨Prog.wf_putW _ _, Prog.wf_coinsAt _ _ _ _ (by decide) (by decide), Prog.wf_putW _ _,
      Prog.wf_coinsAt _ _ _ _ (by decide) (by decide), trivial⟩
  · exact ⟨wf_uniAux _ _ _, trivial, wf_uniAux _ _ _, trivial⟩
  · exact ⟨Prog.wf_appendP _ _ _, Prog.wf_snocN _ _ _, trivial, trivial⟩

/-- **The law of the preparation machine** (`GGM.PreSpec`). -/
theorem run_preM (p : PRG.Params) (t1 t2 : ℕ) (r : List Bool) (hr : r.length = p.outLen) :
    (preM p t1 t2).run (PRG.challengeWord p r) =
      (NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
        (NumberKit.expSampler (2 ^ t2) t2).bind fun i =>
          PMF.pure (encRSt (init ω i r (2 ^ t2))) := by
  rw [preM, Kit.run_machineC _ (wf_preProg p t1 t2) 0 7 (n := inLenP p) (T := preClock p t1 t2) (le_of_eq rfl) _
    (le_of_eq (length_challengeWord' p r hr)), law_preProg p t1 t2 r hr]
  have hv : ∀ t (u : List Bool), u ∈ (BitString.uniformList t).support →
      SigabaNeo.Lattices.Algo.val u = SigabaNeo.Lattices.Algo.val u % 2 ^ t := by
    intro t u hu
    rw [Nat.mod_eq_of_lt]
    have := SigabaNeo.Lattices.Algo.val_lt u
    rwa [BitString.length_of_mem_support_uniformList hu] at this
  rw [← LamportR.bind_coins t1 (2 ^ t1) (fun ω => (NumberKit.expSampler (2 ^ t2) t2).bind fun i =>
    PMF.pure (encRSt (init ω i r (2 ^ t2))))]
  apply Probability.PMF.bind_congr_on_support
  intro l1 hl1
  rw [← hv t1 l1 hl1, ← LamportR.bind_coins t2 (2 ^ t2) (fun i =>
    PMF.pure (encRSt (init (SigabaNeo.Lattices.Algo.val l1) i r (2 ^ t2))))]
  apply Probability.PMF.bind_congr_on_support
  intro l2 hl2
  rw [← hv t2 l2 hl2]

/-! ### The cost -/

theorem size_le_lf : ∀ q : Prog 8, q.LoopFree → q.size ≤ 60 * Prog.pcount q
  | .prim q, _ => by
    have := Prog.pad_le' q
    show (3 + 2 * q.pad) * 12 ≤ 60 * 1
    omega
  | .coin _, _ => by show 37 ≤ 60 * 1; omega
  | .seq a b, h => by
    have := size_le_lf a h.1
    have := size_le_lf b h.2
    show a.size + b.size ≤ 60 * (Prog.pcount a + Prog.pcount b)
    omega
  | .ifBlank _ a b, h => by
    have := size_le_lf a h.1
    have := size_le_lf b h.2
    show a.size + b.size + 1 ≤ 60 * (Prog.pcount a + Prog.pcount b + 1)
    omega
  | .ifBit _ a b, h => by
    have := size_le_lf a h.1
    have := size_le_lf b h.2
    show a.size + b.size + 1 ≤ 60 * (Prog.pcount a + Prog.pcount b + 1)
    omega
  | .loop _ _, h => h.elim

theorem loopFree_outPart1 (t1 t2 : ℕ) : (outPart1 t1 t2).LoopFree :=
  ⟨loopFree_uniAux _ _ _, trivial, loopFree_uniAux _ _ _, trivial⟩

theorem loopFree_outPart2 (p : PRG.Params) (t2 : ℕ) : (outPart2 p t2).LoopFree :=
  ⟨Prog.loopFree_appendP _ _ _, loopFree_snocN _ _ _, trivial, trivial⟩

theorem pcount_outPart1_le (t1 t2 : ℕ) :
    Prog.pcount (outPart1 t1 t2) ≤ 2 * 2 ^ t1 + 5 * t1 + 7 * 2 ^ t2 + 2 := by
  have h1 := pcount_uniAux 4 t1 0
  have h2 := pcount_uniAux 5 t2 0
  have ht := (Nat.lt_two_pow_self (n := t2)).le
  simp only [zero_add, pow_zero] at h1 h2
  show Prog.pcount (uniAux 4 0 t1) + (1 + (Prog.pcount (uniAux 5 0 t2) + 1)) ≤ _
  omega

theorem pcount_outPart2 (p : PRG.Params) (t2 : ℕ) :
    Prog.pcount (outPart2 p t2) = 4 * p.outLen + 2 * 2 ^ t2 + 6 := by
  show Prog.pcount (Prog.appendP (7 : Fin 8) 1 (2 * p.outLen + 1)) +
    (Prog.pcount (Prog.snocN (7 : Fin 8) true (2 * 2 ^ t2)) + (1 + 1)) = _
  rw [Prog.pcount_appendP, pcount_snocN]
  ring

/-- The bound on the longest word, divided by `2^{t₂}`. -/
def alphaP (p : PRG.Params) (t1 : ℕ) : ℕ := 48 * inLenP p + 27 * t1 + 6 * 2 ^ t1 + 4 * p.outLen + 61

theorem two_mul_sq_le {a b G : ℕ} (ha : a ≤ G) (hb : b ≤ G) : b * (2 * (a + b) + 5) ≤ 5 * (G + 1) ^ 2 := by
  have h1 : 2 * (a + b) + 5 ≤ 5 * (G + 1) := by omega
  calc b * (2 * (a + b) + 5) ≤ (G + 1) * (5 * (G + 1)) := Nat.mul_le_mul (by omega) h1
    _ = 5 * (G + 1) ^ 2 := by ring

theorem unfrT_le (M : ℕ) : Prog.unfrT M ≤ 100 * (M + 1) ^ 2 := by
  unfold Prog.unfrT; nlinarith

theorem frT_le (M : ℕ) : Prog.frT M ≤ 100 * (M + 1) ^ 2 := by
  unfold Prog.frT; nlinarith

set_option maxHeartbeats 1000000 in
/-- **The clock** is at most `400 (α · 2^{t₂})²`. -/
theorem preClock_le (p : PRG.Params) (t1 t2 : ℕ) :
    preClock p t1 t2 ≤ 400 * (alphaP p t1 * 2 ^ t2) ^ 2 := by
  have hP1 := pcount_outPart1_le t1 t2
  have hP2 := pcount_outPart2 p t2
  have h1 := Kit.xubp_frame eK (Kit.xubp_prog (Prog.ubp_unfrP (inLenP p))) (by omega)
  have h2 := Kit.xubp_prog (Prog.ubp_prim0 (.clear (1 : Fin 8)) rfl (2 * inLenP p))
  have h3 := Kit.xubp_frame eK (Kit.xubp_prog (Prog.ubp_unfrP (2 * inLenP p))) (by omega)
  have c1 := ubp_lf (Prog.putW (6 : Fin 8) (List.replicate t1 true)) (Prog.loopFree_putW _ _)
    (2 * (2 * inLenP p))
  rw [Prog.pcount_putW, List.length_replicate] at c1
  have c2 := ubp_coinsAt (4 : Fin 8) 6 2 3 (2 * (2 * inLenP p) + (t1 + 1))
  have c3 := ubp_lf (Prog.putW (6 : Fin 8) (List.replicate t2 true)) (Prog.loopFree_putW _ _)
    (2 * (2 * (2 * inLenP p) + (t1 + 1)))
  rw [Prog.pcount_putW, List.length_replicate] at c3
  have c4 := ubp_coinsAt (5 : Fin 8) 6 2 3 (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1))
  have c5 := Prog.ubp_prim0 (.clear (6 : Fin 8)) rfl
    (2 * (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1)))
  have hC := Kit.xubp_prog (c1.seq (c2.seq (c3.seq (c4.seq c5))))
  have d1 := Kit.xubp_prog (ubp_lf (outPart1 t1 t2) (loopFree_outPart1 t1 t2)
    (2 * (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1))))
  have d2 := Kit.xubp_frame eF (Kit.xubp_prog (Prog.ubp_frP
    (2 * (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1)) + Prog.pcount (outPart1 t1 t2))))
    (by omega)
  have d3 := Kit.xubp_prog (ubp_lf (outPart2 p t2) (loopFree_outPart2 p t2)
    (3 * (2 * (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1)) + Prog.pcount (outPart1 t1 t2)) + 1))
  have h := h1.seq (h2.seq (h3.seq (hC.seq (d1.seq (d2.seq d3)))))
  have ht := Kit.totalTimeT_le h (0 : Fin 8) 7
  clear h1 h2 h3 c1 c2 c3 c4 c5 hC d1 d2 d3 h
  unfold preClock
  have hQ1 : 1 ≤ 2 ^ t2 := Nat.one_le_two_pow
  have ht2 : t2 ≤ 2 ^ t2 := (Nat.lt_two_pow_self (n := t2)).le
  have e1 := unfrT_le (inLenP p)
  have e3 := unfrT_le (2 * inLenP p)
  have e6 := frT_le (2 * (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1)) +
    Prog.pcount (outPart1 t1 t2))
  unfold alphaP
  generalize Prog.unfrT (inLenP p) = U1 at e1 ht
  generalize Prog.unfrT (2 * inLenP p) = U3 at e3 ht
  generalize Prog.frT (2 * (2 * (2 * (2 * inLenP p) + (t1 + 1)) + (t2 + 1)) +
    Prog.pcount (outPart1 t1 t2)) = F6 at e6 ht
  generalize Prog.pcount (outPart1 t1 t2) = P1 at hP1 ht e6
  generalize Prog.pcount (outPart2 p t2) = P2 at hP2 ht
  generalize inLenP p = n at ht e1 e3 e6 ⊢
  generalize 2 ^ t2 = Q at hQ1 ht2 hP1 hP2 ⊢
  generalize 2 ^ t1 = W at hP1 ⊢
  subst hP2
  -- the longest word
  have hGa : 3 * (2 * (2 * (2 * (2 * n) + (t1 + 1)) + (t2 + 1)) + P1) + 1 +
      (4 * p.outLen + 2 * Q + 6) + 1 ≤ (48 * n + 27 * t1 + 6 * W + 4 * p.outLen + 61) * Q := by
    have hm : (48 * n + 27 * t1 + 6 * W + 4 * p.outLen + 32) + 29 * Q ≤
        (48 * n + 27 * t1 + 6 * W + 4 * p.outLen + 61) * Q := by nlinarith
    omega
  generalize hGd : 3 * (2 * (2 * (2 * (2 * n) + (t1 + 1)) + (t2 + 1)) + P1) + 1 +
      (4 * p.outLen + 2 * Q + 6) = G at hGa ht
  generalize (48 * n + 27 * t1 + 6 * W + 4 * p.outLen + 61) * Q = A at hGa ⊢
  have g : ∀ a, a ≤ G → (a + 1) ^ 2 ≤ (G + 1) ^ 2 := fun a ha => Nat.pow_le_pow_left (by omega) 2
  have f1 := two_mul_sq_le (a := 2 * (2 * n)) (b := t1 + 1) (G := G) (by omega) (by omega)
  have f3 := two_mul_sq_le (a := 2 * (2 * (2 * n) + (t1 + 1))) (b := t2 + 1) (G := G)
    (by omega) (by omega)
  have f5 := two_mul_sq_le (a := 2 * (2 * (2 * (2 * n) + (t1 + 1)) + (t2 + 1))) (b := P1) (G := G)
    (by omega) (by omega)
  have f7 : (4 * p.outLen + 2 * Q + 6) * (2 * G + 5) ≤ 5 * (G + 1) ^ 2 := by
    have hb : 4 * p.outLen + 2 * Q + 6 ≤ G := by omega
    calc (4 * p.outLen + 2 * Q + 6) * (2 * G + 5) ≤ (G + 1) * (5 * (G + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 5 * (G + 1) ^ 2 := by ring
  have g1 := g n (by omega)
  have g3 := g (2 * n) (by omega)
  have g6 := g (2 * (2 * (2 * (2 * n) + (t1 + 1)) + (t2 + 1)) + P1) (by omega)
  have g2 := g (2 * (2 * n) + (t1 + 1)) (by omega)
  have g4 := g (2 * (2 * (2 * n) + (t1 + 1)) + (t2 + 1)) (by omega)
  have hsq : (G + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hGa 2
  have hGs : G + 1 ≤ (G + 1) ^ 2 := Nat.le_self_pow (by norm_num) (G + 1)
  have hn : n ≤ G := by omega
  refine ht.trans ?_
  have e1' := e1.trans (Nat.mul_le_mul_left 100 g1)
  have e3' := e3.trans (Nat.mul_le_mul_left 100 g3)
  have e6' := e6.trans (Nat.mul_le_mul_left 100 g6)
  have c2' := Nat.mul_le_mul_left 23 g2
  have c4' := Nat.mul_le_mul_left 23 g4
  have hG4 : 2 * (2 * (2 * (2 * n) + (t1 + 1)) + (t2 + 1)) ≤ G := by omega
  linarith

/-- The constant part of the size of the program. -/
def sigma0 : ℕ :=
  2 * Prog.unfrP.size + 72 + Prog.frP.size + (Prog.coinsAt (4 : Fin 8) 6 2 3).size +
    (Prog.coinsAt (5 : Fin 8) 6 2 3).size

/-- The bound on the size, divided by `2^{t₂}`. -/
def betaP (p : PRG.Params) (t1 : ℕ) : ℕ :=
  sigma0 + 60 * (t1 + 1) + 60 + 60 * (2 * 2 ^ t1 + 5 * t1 + 2) + 60 * (4 * p.outLen + 6) + 604

theorem size_preProg_le (p : PRG.Params) (t1 t2 : ℕ) :
    (preProg p t1 t2).size + 4 ≤ betaP p t1 * 2 ^ t2 := by
  have e : (preProg p t1 t2).size = 2 * Prog.unfrP.size + 36 + Prog.frP.size +
      ((Prog.putW (6 : Fin 8) (List.replicate t1 true)).size + (Prog.coinsAt (4 : Fin 8) 6 2 3).size +
        ((Prog.putW (6 : Fin 8) (List.replicate t2 true)).size +
          (Prog.coinsAt (5 : Fin 8) 6 2 3).size + 36)) +
      (outPart1 t1 t2).size + (outPart2 p t2).size := by
    simp only [preProg, XProg.size_seq, XProg.size_frame, XProg.size_prog, coinPart, Prog.size,
      Prim.pad]
    ring
  have s1 := size_le_lf _ (Prog.loopFree_putW (6 : Fin 8) (List.replicate t1 true))
  have s2 := size_le_lf _ (Prog.loopFree_putW (6 : Fin 8) (List.replicate t2 true))
  have s3 := size_le_lf _ (loopFree_outPart1 t1 t2)
  have s4 := size_le_lf _ (loopFree_outPart2 p t2)
  rw [Prog.pcount_putW, List.length_replicate] at s1 s2
  have hP1 := pcount_outPart1_le t1 t2
  have hP2 := pcount_outPart2 p t2
  have hQ1 : 1 ≤ 2 ^ t2 := Nat.one_le_two_pow
  have ht2 : t2 ≤ 2 ^ t2 := (Nat.lt_two_pow_self (n := t2)).le
  rw [e]
  unfold betaP sigma0
  generalize 2 ^ t2 = Q at *
  generalize 2 ^ t1 = W at *
  have hm : (Prog.unfrP.size * 2 + 72 + Prog.frP.size + (Prog.coinsAt (4 : Fin 8) 6 2 3).size +
      (Prog.coinsAt (5 : Fin 8) 6 2 3).size + 60 * (t1 + 1) + 60 + 60 * (2 * W + 5 * t1 + 2) +
      60 * (4 * p.outLen + 6) + 4) + 600 * Q ≤
      (2 * Prog.unfrP.size + 72 + Prog.frP.size + (Prog.coinsAt (4 : Fin 8) 6 2 3).size +
        (Prog.coinsAt (5 : Fin 8) 6 2 3).size + 60 * (t1 + 1) + 60 + 60 * (2 * W + 5 * t1 + 2) +
        60 * (4 * p.outLen + 6) + 604) * Q := by nlinarith
  omega

/-- The cost constant of the preparation. -/
def preC (p : PRG.Params) (t1 : ℕ) : ℕ :=
  400 * alphaP p t1 ^ 2 + 39366 * (betaP p t1 * (betaP p t1 + 36))

/-- **The cost of the preparation machine**: `≤ preC · (2^{t₂})²`. -/
theorem cost_preM_le (p : PRG.Params) (t1 t2 : ℕ) :
    (preM p t1 t2).cost ≤ preC p t1 * (2 ^ t2) ^ 2 := by
  rw [preM, Kit.cost_machineC]
  have hc := preClock_le p t1 t2
  have hs := size_preProg_le p t1 t2
  set S := (preProg p t1 t2).size
  have hb : Nat.size (S + 4) ≤ S + 4 := Nat.size_le.mpr Nat.lt_two_pow_self
  have he : Machine.entryBits 8 (S + 4) 0 ≤ S + 40 := by
    unfold Machine.entryBits; simp; omega
  set Q := 2 ^ t2
  have hd : 6 * (S + 4) * 3 ^ 8 * 3 ^ 0 * Machine.entryBits 8 (S + 4) 0 ≤
      39366 * (betaP p t1 * (betaP p t1 + 36)) * Q ^ 2 := by
    have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
    calc 6 * (S + 4) * 3 ^ 8 * 3 ^ 0 * Machine.entryBits 8 (S + 4) 0
        = 39366 * ((S + 4) * Machine.entryBits 8 (S + 4) 0) := by norm_num; ring
      _ ≤ 39366 * ((betaP p t1 * Q) * (betaP p t1 * Q + 36 * Q)) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul hs
          have : 36 ≤ 36 * Q := by omega
          omega
      _ = 39366 * (betaP p t1 * (betaP p t1 + 36)) * Q ^ 2 := by ring
  have hc' : preClock p t1 t2 ≤ 400 * alphaP p t1 ^ 2 * Q ^ 2 := by
    calc preClock p t1 t2 ≤ 400 * (alphaP p t1 * Q) ^ 2 := hc
      _ = 400 * alphaP p t1 ^ 2 * Q ^ 2 := by ring
  unfold preC
  nlinarith

/-- **The preparation specification** holds. -/
theorem preSpec (p : PRG.Params) (t1 : ℕ) : PreSpec p t1 (preC p t1) 2 :=
  ⟨preM p t1, fun t2 r hr => run_preM p t1 t2 r hr, fun t2 => cost_preM_le p t1 t2⟩

end Foundations.GGMPre
