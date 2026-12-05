import Definitions.Def_Foundations_RSATDF_MachFSI_F

/-!
# The RSA domain sampler `Samp(pk)`

Boneh–Shoup v0.6, Section 10.3: the domain sampler of the RSA trapdoor function, rejection
sampling of `x < n` from `2ℓ`-bit words with at most `T` tries (`0` on failure), as the 42-tape
machine `SchnorrM.machB (2ℓ · T) (setupS …) coreS (outG 1 11 (2ℓ)) nS`.

* The machine first draws `2ℓ · T` fair coins `R` onto tape `2`.
* `setupS`: skip the parameters, `3 := n` (`2ℓ` bits), `10 := 0`, `11 := 0` (`2ℓ` bits each),
  `13 := 1^T` (outer counter), `14 := 1^{2ℓ}` (inner counter template); the found flag `12` is
  blank.
* `coreS = loop 13 bodyS`, one round per try (`NoGrow`): `10 := R.take 2ℓ` (a digit-copy `carry`
  primitive, `cpOp`), drop `2ℓ` bits of `R` (an inner loop on a copy of `14`), `16 := [[10] < n]`
  (`ltP`), and if `16` holds and the flag `12` is blank: `11 := [10]`, raise `12`.
* The output frames tape `11`.

The scan is `MachineLemmas.firstGood` (`iter_Z`), so the law is
`tryLoop ((uniformList 2ℓ).map val) (range n) T = xLoop rp n T` (`map_firstGood`,
`uniformBelow_two_pow`).

Cost: the coins and `1^T` make the loop-free part `O(ℓ T + λ)`, so
`time + descLen ≤ costF · (ℓ + T + λ + size e + 1)^8` (with `X^2` in place of `X` in the
assembly of `Def_Foundations_RSATDF_MachFSI_F`) (`machS_exists_aux`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.RSATDF.FSI

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations RSA MachCommon

/-! ### Pure lemmas -/

/-- Copy the digits of the second word into the first (same length as the first). -/
def cpOp : DigitOp := fun _ y _ => (y, false)

theorem carry_cpOp : ∀ (xs ys : List Bool), xs.length ≤ ys.length →
    (carryOp cpOp xs ys).2 = ys.take xs.length
  | [], _, _ => by simp
  | _ :: xs, [], h => by simp at h
  | _ :: xs, y :: ys, h => by
    simp only [carryOp, cpOp, List.headD_cons, List.tail_cons, List.length_cons,
      List.take_succ_cons]
    rw [carry_cpOp xs ys (by simp at h; omega)]

theorem length_carry_cpOp (xs ys : List Bool) : (carryOp cpOp xs ys).2.length = xs.length :=
  length_carryOp _ _ _

theorem tail_iterate : ∀ (m : ℕ) (r : List Bool), List.tail^[m] r = r.drop m
  | 0, r => rfl
  | m + 1, r => by
    rw [Function.iterate_succ_apply, tail_iterate m r.tail, List.drop_tail]

variable (L : ℕ) (N : List Bool)

/-- The state of the scan: remaining coins `R`, block `X`, result `Z`, flag `F`, comparison `G`. -/
abbrev St := List Bool × List Bool × List Bool × List Bool × List Bool

/-- One round of the scan. -/
def sstep (a : St) : St :=
  let X' := (carryOp cpOp a.2.1 a.1).2
  let b := decide (val X' < val N)
  (a.1.drop L, X', if b = true ∧ a.2.2.2.1 = [] then X' else a.2.2.1,
    if b = true ∧ a.2.2.2.1 = [] then N else a.2.2.2.1, [b])

variable {L N}

theorem iter_found (hN : N ≠ []) : ∀ (m : ℕ) (a : St), a.2.2.2.1 ≠ [] →
    ((sstep L N)^[m] a).2.2.1 = a.2.2.1
  | 0, a, _ => rfl
  | m + 1, a, ha => by
    rw [Function.iterate_succ_apply, iter_found hN m _ (by
      simp only [sstep]; split_ifs with h
      · exact hN
      · exact ha)]
    simp only [sstep]
    rw [if_neg (by rintro ⟨-, h⟩; exact ha h)]

/-- **The scan**: after `m` rounds over `m` blocks, the result is the first block below `n`,
or the initial result. -/
theorem iter_Z (n : ℕ) (hN : N ≠ []) (hNv : val N = n) (hL : 1 ≤ L) :
    ∀ (m : ℕ) (R X Z G : List Bool), R.length = L * m → X.length = L → Z.length = L →
      ((sstep L N)^[m] (R, X, Z, [], G)).2.2.1 =
        match MachineLemmas.firstGood L val (Finset.range n) m R with
        | some x => toBits L x
        | none => Z
  | 0, R, X, Z, G, _, _, _ => by simp [MachineLemmas.firstGood]
  | m + 1, R, X, Z, G, hR, hX, hZ => by
    have hRL : X.length ≤ R.length := by rw [hX, hR]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hX' : (carryOp cpOp X R).2 = R.take L := by rw [carry_cpOp X R hRL, hX]
    rw [Function.iterate_succ_apply]
    simp only [MachineLemmas.firstGood, Finset.mem_range]
    by_cases hb : val (R.take L) < n
    · rw [if_pos hb]
      rw [iter_found hN m _ (by simp only [sstep, hX', hNv, hb]; simp [hN])]
      simp only [sstep, hX', hNv, hb]
      simp only [decide_true, and_self, if_true]
      have hl : (R.take L).length = L := by simp; omega
      have := toBits_val (R.take L); rw [hl] at this; exact this.symm
    · rw [if_neg hb]
      have e : sstep L N (R, X, Z, [], G) = (R.drop L, R.take L, Z, [], [false]) := by
        simp only [sstep, hX', hNv, hb, decide_false]; simp
      rw [e]
      exact iter_Z n hN hNv hL m _ _ _ _ (by simp [hR]; rw [Nat.mul_succ]; omega)
        (by simp; omega) hZ

/-! ### The loop body -/

/-- `ltP` on `0 ↦ 16`, `2 ↦ 10`, `3 ↦ 3`, scratch `19 … 26`. -/
def uL : Fin 11 → Fin 42 := ![16, 19, 10, 3, 20, 21, 22, 23, 24, 25, 26]
theorem uL_inj : Function.Injective uL := by decide
theorem uL_sc : ∀ i : Fin 11, 4 ≤ i.val → 19 ≤ (uL i).val := by decide

/-- Drop as many bits of the coins (tape `2`) as tape `15` has. -/
def innerS : Prog 42 := .loop 15 (.prim (.tail 2))

/-- One try: `10 := R.take 2ℓ`, `R := R.drop 2ℓ`, `16 := [[10] < n]`, keep `[10]` on `11` (and
raise `12`) if it is below `n` and `12` is blank. -/
def bodyS : Prog 42 :=
  .prim (.carry cpOp 10 2) ⨾ (cp 15 14 ⨾ (innerS ⨾ (map uL ltP ⨾
    .ifBit 16 (.ifBlank 12 (cp 11 10 ⨾ cp 12 3) (cp 11 11)) (cp 11 11))))

/-- `T` tries, one per bit of tape `13`. -/
def coreS : Prog 42 := .loop 13 bodyS

theorem run_innerS (L : ℕ) (t : Store 42) (h15 : (t 15).length = L) :
    run innerS t = Function.update (Function.update t 2 ((t 2).drop L)) 15 [] := by
  have hstep : ∀ (a w : List Bool), True →
      run (.prim (.tail 2)) (Function.update (Function.update t 2 a) 15 w) =
        Function.update (Function.update t 2 a.tail) 15 w := by
    intro a w _
    rw [run_tail]
    funext j
    by_cases h2 : j = 2
    · subst h2; simp
    · by_cases h5 : j = 15
      · subst h5; simp
      · simp [h2, h5]
  have := run_loop_iter 15 (.prim (.tail 2)) (fun r => Function.update t 2 r) List.tail
    (fun _ => True) hstep (fun _ _ => trivial) (t 15) (t 2) trivial
  simp only [Function.update_eq_self] at this
  rw [innerS, this, h15, tail_iterate]

theorem run_bodyS (L : ℕ) (t : Store 42) (hB : Blank19 t) (h15 : t 15 = [])
    (h14 : (t 14).length = L) (hl : (t 10).length = (t 3).length) (h0 : t 10 ≠ []) :
    run bodyS t =
      Function.update (Function.update (Function.update (Function.update (Function.update t 10
        (carryOp cpOp (t 10) (t 2)).2) 2 ((t 2).drop L)) 16
        [decide (val (carryOp cpOp (t 10) (t 2)).2 < val (t 3))]) 11
        (if decide (val (carryOp cpOp (t 10) (t 2)).2 < val (t 3)) = true ∧ t 12 = [] then
          (carryOp cpOp (t 10) (t 2)).2 else t 11)) 12
        (if decide (val (carryOp cpOp (t 10) (t 2)).2 < val (t 3)) = true ∧ t 12 = [] then t 3
          else t 12) := by
  set X' := (carryOp cpOp (t 10) (t 2)).2 with hX'
  set b := decide (val X' < val (t 3)) with hb
  simp only [bodyS, run_seq, run_prim, Prim.apply]
  set s2 := Function.update (Function.update t 10 X') 15 (Function.update t 10 X' 14) with hs2
  rw [run_innerS L s2 (by simp [hs2, h14])]
  set s3 := Function.update (Function.update s2 2 ((s2 2).drop L)) 15 [] with hs3
  have hB3 : Blank19 s3 := (((hB.update (by decide) _).update (by decide) _).update (by decide)
    _).update (by decide) _
  have e10 : s3 10 = X' := by simp [hs3, hs2]
  have e3 : s3 3 = t 3 := by simp [hs3, hs2]
  rw [run_map_ltP uL_inj uL_sc (by decide) s3 hB3 (by
      show (s3 10).length = (s3 3).length
      rw [e10, e3, hX', length_carry_cpOp, hl])
    (by show s3 10 ≠ []; rw [e10, hX']; intro h; apply h0
        have := length_carry_cpOp (t 10) (t 2); rw [h] at this; exact List.eq_nil_of_length_eq_zero this.symm)]
  simp only [show uL 0 = 16 from rfl, show uL 2 = 10 from rfl, show uL 3 = 3 from rfl, e10, e3,
    ← hb]
  rw [run_ifBit]
  have e2 : s2 2 = t 2 := by simp [hs2]
  have e12 : Function.update s3 16 [b] 12 = t 12 := by simp [hs3, hs2]
  have e16 : Function.update s3 16 [b] 16 = [b] := by simp
  rw [e16]
  by_cases hbt : b = true
  · simp only [hd, List.headD_cons, hbt, if_true, run_ifBlank, e12]
    by_cases h12 : t 12 = []
    · simp only [h12, if_true, true_and, run_seq, run_copy]
      funext j; fin_cases j <;> simp [hs3, hs2, h15, h12]
    · simp only [h12, if_false, and_false, run_copy]
      funext j; fin_cases j <;> simp [hs3, hs2, h15, h12]
  · simp only [hd, List.headD_cons, hbt, if_false, Bool.false_eq_true, false_and, run_copy]
    funext j; fin_cases j <;> simp [hs3, hs2, h15]

/-! ### The loop -/

/-- The store of a scan state `a` over the base store `s`. -/
def GS (s : Store 42) (a : St) : Store 42 :=
  Function.update (Function.update (Function.update (Function.update (Function.update s 2 a.1) 10
    a.2.1) 11 a.2.2.1) 12 a.2.2.2.1) 16 a.2.2.2.2

theorem run_coreS (L : ℕ) (s : Store 42) (hB : Blank19 s) (h15 : s 15 = [])
    (h14 : (s 14).length = L) (h10 : (s 10).length = L) (h3 : (s 3).length = L) (hL : 1 ≤ L) :
    run coreS s = Function.update (GS s ((sstep L (s 3))^[(s 13).length]
      (s 2, s 10, s 11, s 12, s 16))) 13 [] := by
  have hstep : ∀ (a : St) (w : List Bool), a.2.1.length = L →
      run bodyS (Function.update (GS s a) 13 w) = Function.update (GS s (sstep L (s 3) a)) 13 w := by
    intro a w ha
    obtain ⟨R, X, Z, F, G⟩ := a
    simp only at ha
    rw [run_bodyS L _ (by
        simp only [GS]
        exact (((((hB.update (by decide) _).update (by decide) _).update (by decide) _).update
          (by decide) _).update (by decide) _).update (by decide) _)
      (by simp [GS, h15]) (by simp [GS, h14]) (by simp [GS, ha, h3])
      (by simp [GS]; intro h; rw [h] at ha; simp at ha; omega)]
    funext j; fin_cases j <;> simp [GS, sstep]
  have hI : ∀ a : St, a.2.1.length = L → (sstep L (s 3) a).2.1.length = L := by
    intro a ha; simp only [sstep]; rw [length_carry_cpOp, ha]
  have e : s = Function.update (GS s (s 2, s 10, s 11, s 12, s 16)) 13 (s 13) := by
    simp only [GS, Function.update_eq_self]
  have := run_loop_iter 13 bodyS (GS s) (sstep L (s 3)) (fun a => a.2.1.length = L) hstep hI
    (s 13) (s 2, s 10, s 11, s 12, s 16) h10
  rw [← e] at this
  rw [coreS, this]

/-! ### Setup and output -/

/-- Skip the parameters, `3 := n`, `10 := 0`, `11 := 0`, `13 := 1^T`, `14 := 1^{2ℓ}`. -/
def setupS (L T Fp : ℕ) : Prog 42 :=
  NumberKit.dropN 0 Fp ⨾ SchnorrImpl.rd 3 L [] ⨾ NumberKit.emitW 10 (toBits L 0) ⨾
    NumberKit.emitW 11 (toBits L 0) ⨾ NumberKit.emitW 13 (List.replicate T true) ⨾
    NumberKit.emitW 14 (List.replicate L true)

/-- Frame tape `11` onto the output. -/
def postS (L : ℕ) : Prog 42 := outG 1 11 L

theorem firstGood_match (L n T : ℕ) (u : List Bool) :
    (match MachineLemmas.firstGood L val (Finset.range n) T u with
      | some x => toBits L x
      | none => toBits L 0) =
      toBits L ((MachineLemmas.firstGood L val (Finset.range n) T u).getD 0) := by
  cases MachineLemmas.firstGood L val (Finset.range n) T u <;> rfl

theorem out_S (L T n Fp : ℕ) (pw : List Bool) (hFp : Fp = (MultiTapeTM.frame pw).length)
    (hL : 1 ≤ L) (hn : n < 2 ^ L) (u : List Bool) (hu : u.length = L * T) :
    run (postS L) (run coreS (run (setupS L T Fp)
      (Function.update (inputStore 0 (encodeTuple [pw, toBits L n])) 2 u))) 1 =
      encodeTuple [toBits L ((MachineLemmas.firstGood L val (Finset.range n) T u).getD 0)] := by
  set s0 := Function.update (inputStore (0 : Fin 42) (encodeTuple [pw, toBits L n])) 2 u with hs0
  have hB0 : Blank19 s0 := (blank_input _).update (by decide) _
  have e0 : s0 0 = MultiTapeTM.frame pw ++ encodeTuple [toBits L n] := by
    simp [hs0, inputStore, SchnorrImpl.frame_append]
  set s1 := run (NumberKit.dropN 0 Fp) s0 with hs1
  have h1 : s1 = Function.update s0 0 (encodeTuple [toBits L n]) :=
    SchnorrImpl.run_skip s0 pw _ e0 Fp hFp
  set s2 := run (SchnorrImpl.rd 3 L []) s1 with hs2
  have h2 : s2 = Function.update (Function.update s1 0 []) 3 (s1 3 ++ toBits L n ++ []) :=
    SchnorrImpl.run_rd (o := 3) (by decide) _ (toBits L n) [] _
      (by rw [h1]; simp [SchnorrImpl.frame_append, Prog.encodeTuple_nil]) L (length_toBits _ _)
  have hset : run (setupS L T Fp) s0 = run (NumberKit.emitW 14 (List.replicate L true))
      (run (NumberKit.emitW 13 (List.replicate T true)) (run (NumberKit.emitW 11 (toBits L 0))
        (run (NumberKit.emitW 10 (toBits L 0)) s2))) := rfl
  rw [hset]
  simp only [NumberKit.run_emitW]
  set sS := Function.update (Function.update (Function.update (Function.update s2 10
    (s2 10 ++ toBits L 0)) 11 (Function.update s2 10 (s2 10 ++ toBits L 0) 11 ++ toBits L 0)) 13
    (Function.update (Function.update s2 10 (s2 10 ++ toBits L 0)) 11
      (Function.update s2 10 (s2 10 ++ toBits L 0) 11 ++ toBits L 0) 13 ++ List.replicate T true))
    14 (Function.update (Function.update (Function.update s2 10 (s2 10 ++ toBits L 0)) 11
      (Function.update s2 10 (s2 10 ++ toBits L 0) 11 ++ toBits L 0)) 13
      (Function.update (Function.update s2 10 (s2 10 ++ toBits L 0)) 11
        (Function.update s2 10 (s2 10 ++ toBits L 0) 11 ++ toBits L 0) 13 ++
          List.replicate T true) 14 ++ List.replicate L true) with hsS
  have hB : Blank19 sS := by
    rw [hsS, h2, h1]
    exact ((((((hB0.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _
  have bl : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := fun j a b => by
    simp [hs0, inputStore, a, b]
  have f15 : sS 15 = [] := by simp [hsS, h2, h1, bl 15 (by decide) (by decide)]
  have f14 : sS 14 = List.replicate L true := by simp [hsS, h2, h1, bl 14 (by decide) (by decide)]
  have f13 : sS 13 = List.replicate T true := by
    simp [hsS, h2, h1, bl 13 (by decide) (by decide)]
  have f10 : sS 10 = toBits L 0 := by simp [hsS, h2, h1, bl 10 (by decide) (by decide)]
  have f11 : sS 11 = toBits L 0 := by simp [hsS, h2, h1, bl 11 (by decide) (by decide)]
  have f12 : sS 12 = [] := by simp [hsS, h2, h1, bl 12 (by decide) (by decide)]
  have f3 : sS 3 = toBits L n := by simp [hsS, h2, h1, bl 3 (by decide) (by decide)]
  have f2 : sS 2 = u := by simp [hsS, h2, h1, hs0]
  have f1 : sS 1 = [] := by simp [hsS, h2, h1, bl 1 (by decide) (by decide)]
  rw [run_coreS L sS hB f15 (by rw [f14]; simp) (by rw [f10]; simp) (by rw [f3]; simp) hL]
  rw [f13, f2, f10, f11, f12, f3, List.length_replicate]
  have hz := iter_Z (L := L) (N := toBits L n) n (by
      intro h; have := congrArg List.length h; simp at this; omega)
    (ModArith.toBits_lt_val hn) hL T u (toBits L 0) (toBits L 0) (sS 16) hu (by simp) (by simp)
  rw [firstGood_match] at hz
  set z := (MachineLemmas.firstGood L val (Finset.range n) T u).getD 0
  set S' := Function.update (GS sS ((sstep L (toBits L n))^[T] (u, toBits L 0, toBits L 0, [],
    sS 16))) 13 []
  have g11 : S' 11 = toBits L z := by simp [S', GS, hz]
  have g1 : S' 1 = [] := by simp [S', GS, f1]
  rw [postS, run_outG (by decide) _ _ (by rw [g11]; simp)]
  simp [g1, g11, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    List.take_of_length_le (le_of_eq (length_toBits L z))]

/-! ### The machine `Samp` and its cost -/

/-- The input bound of `Samp`: the parameters frame and one `2ℓ`-bit frame. -/
def nS (tp : TDF.Params) (L : ℕ) : ℕ := Fpw tp + 2 * L + 1
/-- A bound on the primitives of the coins and the setup of `Samp`. -/
def AS (tp : TDF.Params) (L T : ℕ) : ℕ := 3 * (L * T) + Fpw tp + 6 * L + T + 10

theorem size_coreS : coreS.size ≤ 62000 := by
  simp only [coreS, bodyS, innerS, Prog.size, Prog.size_map, size_ltP, Prim.pad]; norm_num

theorem shape_S (tp : TDF.Params) (L T : ℕ) :
    Shape (L * T) (setupS L T (Fpw tp)) coreS (postS L) (AS tp L T) (BF L) where
  lf_setup := ⟨lf_dropN _ _, SchnorrImpl.lf_rd _ _ _, lf_emitW _ _, lf_emitW _ _, lf_emitW _ _,
    lf_emitW _ _⟩
  cf_setup := SchnorrImpl.cf_seq (NumberKit.coinFree_dropN _ _) (SchnorrImpl.cf_seq
    (SchnorrImpl.cf_rd _ _ _) (SchnorrImpl.cf_seq (NumberKit.coinFree_emitW _ _)
    (SchnorrImpl.cf_seq (NumberKit.coinFree_emitW _ _) (SchnorrImpl.cf_seq
    (NumberKit.coinFree_emitW _ _) (NumberKit.coinFree_emitW _ _)))))
  wf_setup := ⟨NumberKit.wf_dropN _ _, SchnorrImpl.wf_rd _ _ _, NumberKit.wf_emitW _ _,
    NumberKit.wf_emitW _ _, NumberKit.wf_emitW _ _, NumberKit.wf_emitW _ _⟩
  ng_core := rfl
  wf_core := wf_of_wfB (by decide)
  tbC_core := by decide
  tbD_core := by decide
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := by
    simp only [setupS, pcount, DHM.pcount_dropN, SchnorrImpl.pcount_rd, pcount_emitW,
      length_toBits, List.length_replicate, List.length_nil, AS]
    omega
  pc_post := by rw [postS, pcount_outG, BF]

/-- The machine `Samp`. -/
noncomputable def machS (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) : Machine :=
  machB (2 * rp.primeBits * T) (setupS (2 * rp.primeBits) T (Fpw tp)) coreS
    (postS (2 * rp.primeBits)) (nS tp (2 * rp.primeBits))

theorem map_congr_support' {α β : Type} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha]; simp

theorem machS_exists_aux : ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ),
    3 ≤ rp.primeBits →
    ∃ M : Machine,
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      ∀ n : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) →
        M.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n]) =
          (RSATDF.xLoop rp n T).map fun ox => encodeTuple [natWord (2 * rp.primeBits) (ox.getD 0)] := by
  refine ⟨costF, 8, fun tp rp T hℓ => ⟨machS tp rp T, ?_, ?_⟩⟩
  · set X := rp.primeBits + T + tp.secBits + rp.e.size + 1 with hX
    have hF := Fpw_eq tp
    have hm : rp.primeBits * T ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    have hXX : X ≤ X * X := Nat.le_mul_self X
    have hLT : 2 * rp.primeBits * T = 2 * (rp.primeBits * T) := by ring
    have hY : nS tp (2 * rp.primeBits) + AS tp (2 * rp.primeBits) T + BF (2 * rp.primeBits) + 2 ≤
        100 * X ^ 2 := by
      simp only [nS, AS, BF, sq, hLT]; omega
    have hZ : 60 * AS tp (2 * rp.primeBits) T + 60 * BF (2 * rp.primeBits) + 62000 +
        nS tp (2 * rp.primeBits) + 5 ≤ 70000 * X ^ 2 := by
      simp only [nS, AS, BF, sq, hLT]; omega
    have := cost_assembly (SchnorrImpl.mach_cost_le (shape_S tp _ _) size_coreS _ _ _ hY hZ) rfl
    rw [← pow_mul] at this
    exact this
  · intro n hn1 hn
    have hL : 1 ≤ 2 * rp.primeBits := by omega
    simp only [natWord_eq_toBits]
    rw [machS, run_machB (shape_S tp _ _), List.take_of_length_le (by
        simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, nS, Fpw]; omega)]
    rw [map_congr_support' _ (fun u hu => out_S (2 * rp.primeBits) T n (Fpw tp)
      (TDF.paramsWord tp) rfl hL hn u (BitString.length_of_mem_support_uniformList hu))]
    rw [show (fun u => encodeTuple [toBits (2 * rp.primeBits)
        ((MachineLemmas.firstGood (2 * rp.primeBits) val (Finset.range n) T u).getD 0)]) =
        (fun ox : Option ℕ => encodeTuple [toBits (2 * rp.primeBits) (ox.getD 0)]) ∘
          MachineLemmas.firstGood (2 * rp.primeBits) val (Finset.range n) T from rfl,
      ← PMF.map_comp, MachineLemmas.map_firstGood, MachineLemmas.uniformBelow_two_pow]
    rfl

end Foundations.RSATDF.FSI
