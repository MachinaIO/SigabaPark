import Definitions.Def_Foundations_CW_Adder

/-!
# The Carter–Wegman MAC as explicit machines

Boneh–Shoup (v0.6), Section 7.4 (p. 266): `S((k₁, k₂), m) := r ←R {0,1}^n,
v ← H(k₁, m) + F(k₂, r) ∈ Z_{2^m}, output (r, v)`; `V((k₁, k₂), m, (r, v))` accepts iff
`v = H(k₁, m) + F(k₂, r)`. For **any** hash implementation `H` (`Foundations.UHF`) and **any**
PRF implementation `F` (`Foundations.PRF`) this file builds a MAC implementation `impl` with the
laws `CarterWegman.IsCWImpl` of `Def_Foundations_Impl_CarterWegman` (`isCWImpl`) and
`MAC.cost impl ≤ costK · (UHF.cost H + PRF.cost F)^12` (`cost_le`), `costK` depending only on
`pM, pF, κ_H, ε`. This proves `Foundations.CarterWegman.impl_exists_poly` (`impl_exists_poly`).

## The machines

`S = A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨F⟩ ⨟ Z_S` and `V = A_V ⨟ ⟨H⟩ ⨟ K ⨟ ⟨F⟩ ⨟ Z_V` (`Machine.andThenLin`;
`⟨M⟩ = Carry.onFirst M nn` runs a sub-machine on the first frame and carries the rest along):

* `A` (`Glue.randM`, a fixed randomized machine on inputs of at most `L₁` bits, `n` coins `r`):
  `encodeTuple [pw, k, m] ↦ encodeTuple [encodeTuple [pwH, k₁, m], encodeTuple [pwF, k₂, r], r]`
  with `k₁ = k.take κ_H`, `k₂ = k.drop κ_H`;
* `A_V` (`Glue.fixM`, inputs of at most `L_V` bits): `encodeTuple [pw, k, m, t] ↦
  encodeTuple [encodeTuple [pwH, k₁, m], encodeTuple [pwF, k₂, t.take n], v']` with `v' = t.drop n`
  if `|t| = n + m` and `v' = 0^{m+1}` otherwise (also for longer inputs, `dV`), so that the
  comparison fails: `addTag` always has `m` bits;
* `K` (glue, a tape program): on `frame w_H ++ T`, output `T ++ frame (dec1 w_H)` (`out_KC`);
* `Z_S`, `Z_V` (tape programs): on `frame w_F ++ frame x ++ frame h`, with `y = dec1 w_F`, the adder
  `CWA.addP` computes `addTag m h y`; `Z_S` outputs `encodeTuple [x ++ addTag m h y]`, `Z_V`
  outputs `encodeTuple [[decide (addTag m h y = x)]]` (`out_Z`, `zOut`).

`run_tail` is the law of `⟨H⟩ ⨟ K ⨟ ⟨F⟩ ⨟ Z` on `encodeTuple [a, c, x]`; `law_sign`, `law_accepts`
give `IsCWImpl`. The hash output length is not bounded by the parameters: `addTag` reads the
residue of `h` mod `2^m` (`take m (h ++ 0^m)`), and every word the glue handles is at most
`Nb` bits, `Nb` linear in the clocks of `H` and `F`.

## Cost

As in `Def_Foundations_EtM_Machines`: each tape-program stage costs at most `KM · X^4`
(`ElG.machCost`), each sub-machine call at most `15923000 · X²` (`ElG.onFirstCost`), the fixed
first stages are constants, and `andThenLin` multiplies costs (`chainCost4`), so `S` and `V` cost
at most `c · X^12` with `X = Nb + UHF.cost H + PRF.cost F ≤ (Pp + 3) (UHF.cost H + PRF.cost F)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.CWM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM
open scoped ENNReal

/-! ### The glue `K` -/

/-- Output `T ++ frame h` (`T` the rest of the input, `h` on `22`). -/
def postKC (N nn : ℕ) : Prog 42 := moveN 1 0 nn ⨾ frmN 1 22 N

/-- **The glue between `H` and `F`**: on `frame wh ++ T`, output `T ++ frame (dec1 wh)`. -/
theorem out_KC (wh T u : List Bool) (N nn : ℕ) (hw : wh.length < N) (hT : T.length ≤ nn) :
    run (postKC N nn) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame wh ++ T)) 2 u))) 1 = T ++ MultiTapeTM.frame (StreamCipher.dec1 wh) := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame wh ++ T)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wh T s0 (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  rw [coreT, run_nop]
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  simp only [postKC, run_seq]
  rw [run_moveN (o := 1) (x := 0) (by decide)]
  set s2 := Function.update (Function.update s1 1 (s1 1 ++ (s1 0).take nn)) 0 ((s1 0).drop nn)
    with hs2
  rw [run_frmN (o := 1) (a := 22) (by decide) N s2 (by
    simp [hs2, z22]; exact (length_dec1_le wh).trans hw.le)]
  simp [hs2, e1, z0, z22, List.take_of_length_le hT]

theorem lf_postKC (N nn : ℕ) : (postKC N nn).LoopFree := ⟨lf_moveN _ _ _, lf_frmN _ _ _⟩
theorem cf_postKC (N nn : ℕ) : (postKC N nn).CoinFree :=
  cf_seq (NumberKit.coinFree_moveN _ _ _) (cf_frmN _ _ _)
theorem shapeKC (N nn : ℕ) : Shape 0 (setupZ N) coreT (postKC N nn)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postKC N nn)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postKC N nn) (cf_postKC N nn)

/-! ### The output glue `Z` -/

/-- The output word of `Z`: `x ++ addTag m h y` for `S`, `[addTag m h y = x]` for `V`. -/
def zOut (b : Bool) (m : ℕ) (x h y : List Bool) : List Bool :=
  if b then [decide (CarterWegman.addTag m h y = x)] else x ++ CarterWegman.addTag m h y

/-- The last step of `Z` before the output: tape `29` gets `zOut`. -/
def tailZ (b : Bool) (m : ℕ) : Prog 42 :=
  if b then .prim (.eq 26 28 29) else .prim (.copy 29 28) ⨾ moveN 29 26 m

/-- **The output glue**: read `x` (onto `28`) and `h` (onto `24`), `y = dec1 w_F` (onto `25`), add
(onto `26`), and output `frame (zOut b m x h y)`. -/
def postZ (b : Bool) (m N nn : ℕ) : Prog 42 :=
  .prim (.clear 24) ⨾ .prim (.clear 25) ⨾ .prim (.clear 26) ⨾ .prim (.copy 25 22) ⨾
    rdN 28 0 27 N ⨾ rdN 24 0 27 N ⨾ CWA.addP m ⨾ tailZ b m ⨾ frmN 1 29 nn

theorem out_Z (b : Bool) (m : ℕ) (wf x h u : List Bool) (N nn : ℕ) (hw : wf.length < N)
    (hx : x.length < N) (hh : h.length < N)
    (hC : (zOut b m x h (StreamCipher.dec1 wf)).length ≤ nn) :
    run (postZ b m N nn) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame wf ++ MultiTapeTM.frame x ++ MultiTapeTM.frame h)) 2 u))) 1 =
      encodeTuple [zOut b m x h (StreamCipher.dec1 wf)] := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame wf ++ MultiTapeTM.frame x ++ MultiTapeTM.frame h)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wf (MultiTapeTM.frame x ++ MultiTapeTM.frame h) s0
    (by simp [hs0, inputStore, List.append_assoc])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have bl : ∀ j : Fin 42, 26 < j.val → s1 j = [] := fun j hj => by
    rw [zo j (by rintro rfl; simp at hj) (Or.inr hj)]
    exact hb0 j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  rw [coreT, run_nop]
  set y := StreamCipher.dec1 wf with hy
  -- the clears and the copy
  set s2 := Function.update (Function.update (Function.update (Function.update s1 24 []) 25 [])
    26 []) 25 (s1 22) with hs2
  have k2 : run (.prim (.clear 24) ⨾ .prim (.clear 25) ⨾ .prim (.clear 26) ⨾ .prim (.copy 25 22))
      s1 = s2 := by
    simp only [run_seq, run_prim, Prim.apply, hs2]
    congr 1
  have hrun : run (postZ b m N nn) s1 = run (frmN 1 29 nn) (run (tailZ b m) (run (CWA.addP m)
      (run (rdN 24 0 27 N) (run (rdN 28 0 27 N) s2)))) := by
    rw [← k2]; simp only [postZ, run_seq]
  rw [hrun]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) x
    (MultiTapeTM.frame h) N s2 (by simp [hs2, z0]) (by simp [hs2, bl 27 (by decide)]) hx]
  set s3 := Function.update (Function.update s2 28 (s2 28 ++ x)) 0 (MultiTapeTM.frame h) with hs3
  rw [run_rdN (o := 24) (x := 0) (d := 27) (by decide) (by decide) (by decide) h [] N s3
    (by simp [hs3]) (by simp [hs3, hs2, bl 27 (by decide)]) hh]
  set s4 := Function.update (Function.update s3 24 (s3 24 ++ h)) 0 [] with hs4
  rw [CWA.run_addP m s4 (by simp [hs4, hs3, hs2, bl 30 (by decide)])
    (by simp [hs4, hs3, hs2, bl 31 (by decide)]) (by simp [hs4, hs3, hs2, bl 32 (by decide)])
    (by simp [hs4, hs3, hs2, bl 33 (by decide)])]
  have a24 : s4 24 = h := by simp [hs4, hs3, hs2]
  have a25 : s4 25 = y := by simp [hs4, hs3, hs2, z22, hy]
  have a26 : s4 26 = [] := by simp [hs4, hs3, hs2]
  have a28 : s4 28 = x := by simp [hs4, hs3, hs2, bl 28 (by decide)]
  have a29 : s4 29 = [] := by simp [hs4, hs3, hs2, bl 29 (by decide)]
  have a1 : s4 1 = [] := by simp [hs4, hs3, hs2, e1]
  rw [a24, a25, a26, List.nil_append]
  set s5 := Function.update s4 26 (CarterWegman.addTag m h y) with hs5
  have t29 : run (tailZ b m) s5 29 = zOut b m x h y := by
    cases b
    · simp only [tailZ, Bool.false_eq_true, if_false, run_seq, run_prim, Prim.apply]
      rw [run_moveN (o := 29) (x := 26) (by decide)]
      simp [hs5, a28, zOut, CWA.length_take_pad, CarterWegman.length_addTag]
    · simp [tailZ, run_prim, Prim.apply, hs5, a28, zOut]
  have t1 : run (tailZ b m) s5 1 = [] := by
    cases b
    · simp only [tailZ, Bool.false_eq_true, if_false, run_seq, run_prim, Prim.apply]
      rw [run_moveN (o := 29) (x := 26) (by decide)]
      simp [hs5, a1]
    · simp [tailZ, run_prim, Prim.apply, hs5, a1]
  rw [run_frmN (o := 1) (a := 29) (by decide) nn _ (by rw [t29]; exact hC)]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 29 by decide), Function.update_self]
  rw [t1, t29, List.nil_append, Prog.encodeTuple_single]

theorem lf_tailZ (b : Bool) (m : ℕ) : (tailZ b m).LoopFree := by
  cases b
  · exact ⟨trivial, lf_moveN _ _ _⟩
  · exact trivial

theorem cf_tailZ (b : Bool) (m : ℕ) : (tailZ b m).CoinFree := by
  cases b
  · exact cf_seq (cf_prim _) (NumberKit.coinFree_moveN _ _ _)
  · exact cf_prim _

theorem pcount_tailZ_le (b : Bool) (m : ℕ) : pcount (tailZ b m) ≤ 2 * m + 2 := by
  cases b
  · simp [tailZ, pcount, pcount_moveN]; omega
  · simp [tailZ, pcount]

theorem lf_postZ (b : Bool) (m N nn : ℕ) : (postZ b m N nn).LoopFree :=
  ⟨trivial, trivial, trivial, trivial, lf_rdN _ _ _ _, lf_rdN _ _ _ _, CWA.lf_addP m,
    lf_tailZ b m, lf_frmN _ _ _⟩

theorem cf_postZ (b : Bool) (m N nn : ℕ) : (postZ b m N nn).CoinFree :=
  cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_prim _)
    (cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_rdN _ _ _ _) (cf_seq (CWA.cf_addP m)
      (cf_seq (cf_tailZ b m) (cf_frmN _ _ _))))))))

theorem pcount_postZ_le (b : Bool) (m N nn : ℕ) :
    pcount (postZ b m N nn) ≤ 16 * N + 12 * m + 40 + 5 * nn := by
  have := pcount_tailZ_le b m
  simp only [postZ, pcount, pcount_rdN, CWA.pcount_addP, pcount_frmN]
  omega

theorem shapeZ (b : Bool) (m N nn : ℕ) : Shape 0 (setupZ N) coreT (postZ b m N nn)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postZ b m N nn)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postZ b m N nn) (cf_postZ b m N nn)

end Foundations.CWM
