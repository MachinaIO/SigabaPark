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

/-! ### Words and bounds -/

section Params

variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)
  (fImpl : Impl PRF.sig)

/-- The parameters word of the MAC. -/
def pwM : List Bool := MAC.paramsWord pM
/-- The parameters word of the hash (the `ε`-DUF of `I_CW`). -/
def pwH : List Bool := UHF.dufParamsWord (CarterWegman.dufParams pM pF hashKeyLen eps)
/-- The parameters word of the PRF. -/
def pwF : List Bool := PRF.paramsWord pF

/-- The hash machine. -/
abbrev Hm : Machine := hImpl.machine UHF.Alg.hash
/-- The PRF machine. -/
abbrev Fm : Machine := fImpl.machine PRF.Alg.eval

/-- The bound on the variable-length words the glue handles. -/
def Nb : ℕ :=
  2 * ((pwM pM).length + (pwH pM pF hashKeyLen eps).length + (pwF pF).length + pM.keyLen +
    hashKeyLen + (encFinset pM.msgLens).length + pF.inLen + pF.outLen + (Hm hImpl).time +
    (Fm fImpl).time) + 10

/-- The bound on the inputs of the stages. -/
def nn : ℕ := 8 * Nb pM pF hashKeyLen eps hImpl fImpl

/-- The bound on the input of `A`. -/
def L1 : ℕ := 2 * (pwM pM).length + 2 * pM.keyLen + 2 * (encFinset pM.msgLens).length + 3

/-- The bound on the input of `A_V`. -/
def LV : ℕ := L1 pM + 2 * (pF.inLen + pF.outLen) + 1

/-- The function of `A` (input word, coins). -/
noncomputable def hS (x r : List Bool) : List Bool :=
  match decodeArgs 3 x with
  | some [_, k, m] => encodeTuple [encodeTuple [pwH pM pF hashKeyLen eps, k.take hashKeyLen, m],
      encodeTuple [pwF pF, k.drop hashKeyLen, r], r]
  | _ => []

/-- The forged value `v'` of `A_V`: `t.drop n` for a tag of `n + m` bits, else `m + 1` zeros. -/
def vW (t : List Bool) : List Bool :=
  if t.length = pF.inLen + pF.outLen then t.drop pF.inLen else List.replicate (pF.outLen + 1) false

/-- The default output of `A_V`. -/
def dV : List Bool := encodeTuple [[], [], List.replicate (pF.outLen + 1) false]

/-- The function of `A_V`. -/
noncomputable def hV (x : List Bool) : List Bool :=
  match decodeArgs 4 x with
  | some [_, k, m, t] => encodeTuple [encodeTuple [pwH pM pF hashKeyLen eps, k.take hashKeyLen, m],
      encodeTuple [pwF pF, k.drop hashKeyLen, t.take pF.inLen], vW pF t]
  | _ => dV pF

/-- `A`. -/
noncomputable def machA : Machine := Glue.randM (L1 pM) pF.inLen (hS pM pF hashKeyLen eps) []

/-- `A_V`. -/
noncomputable def machAV : Machine := Glue.fixM (LV pM pF) (hV pM pF hashKeyLen eps) (dV pF)

/-- `K`. -/
noncomputable def machK : Machine :=
  machB 0 (setupZ (Nb pM pF hashKeyLen eps hImpl fImpl)) coreT
    (postKC (Nb pM pF hashKeyLen eps hImpl fImpl) (nn pM pF hashKeyLen eps hImpl fImpl))
    (nn pM pF hashKeyLen eps hImpl fImpl)

/-- `Z_S` (`b = false`) and `Z_V` (`b = true`). -/
noncomputable def machZ (b : Bool) : Machine :=
  machB 0 (setupZ (Nb pM pF hashKeyLen eps hImpl fImpl)) coreT
    (postZ b pF.outLen (Nb pM pF hashKeyLen eps hImpl fImpl) (nn pM pF hashKeyLen eps hImpl fImpl))
    (nn pM pF hashKeyLen eps hImpl fImpl)

/-- The common tail `⟨H⟩ ⨟ K ⨟ ⟨F⟩ ⨟ Z`. -/
noncomputable def tailM (b : Bool) : Machine :=
  (Carry.onFirst (Hm hImpl) (nn pM pF hashKeyLen eps hImpl fImpl)).andThenLin
    ((machK pM pF hashKeyLen eps hImpl fImpl).andThenLin
      ((Carry.onFirst (Fm fImpl) (nn pM pF hashKeyLen eps hImpl fImpl)).andThenLin
        (machZ pM pF hashKeyLen eps hImpl fImpl b)))

/-- **`S`**. -/
noncomputable def signM : Machine :=
  (machA pM pF hashKeyLen eps).andThenLin (tailM pM pF hashKeyLen eps hImpl fImpl false)

/-- **`V`**. -/
noncomputable def verM : Machine :=
  (machAV pM pF hashKeyLen eps).andThenLin (tailM pM pF hashKeyLen eps hImpl fImpl true)

theorem deterministic_verM : (verM pM pF hashKeyLen eps hImpl fImpl).Deterministic := by
  have hK := deterministic_machB (shapeKC (Nb pM pF hashKeyLen eps hImpl fImpl)
    (nn pM pF hashKeyLen eps hImpl fImpl)) (nn pM pF hashKeyLen eps hImpl fImpl)
  have hZ := deterministic_machB (shapeZ true pF.outLen (Nb pM pF hashKeyLen eps hImpl fImpl)
    (nn pM pF hashKeyLen eps hImpl fImpl)) (nn pM pF hashKeyLen eps hImpl fImpl)
  exact Carry.deterministic_andThenLin _ _ (Glue.deterministic_fixM _ _ _)
    (Carry.deterministic_andThenLin _ _
      (Carry.deterministic_onFirst _ (hImpl.deterministic UHF.Alg.hash rfl) _)
      (Carry.deterministic_andThenLin _ _ hK (Carry.deterministic_andThenLin _ _
        (Carry.deterministic_onFirst _ (fImpl.deterministic PRF.Alg.eval rfl) _) hZ)))

/-- **The Carter–Wegman implementation** built from `H` and `F`. -/
noncomputable def impl : Impl MAC.sig where
  machine a := if a = MAC.Alg.sign then signM pM pF hashKeyLen eps hImpl fImpl
    else verM pM pF hashKeyLen eps hImpl fImpl
  deterministic a ha := by
    by_cases h0 : a = MAC.Alg.sign
    · subst h0; exact absurd ha (by decide)
    · simp only [h0, if_false]
      exact deterministic_verM pM pF hashKeyLen eps hImpl fImpl

theorem machine_sign : (impl pM pF hashKeyLen eps hImpl fImpl).machine MAC.Alg.sign =
    signM pM pF hashKeyLen eps hImpl fImpl := by simp [impl]

theorem machine_verify : (impl pM pF hashKeyLen eps hImpl fImpl).machine MAC.Alg.verify =
    verM pM pF hashKeyLen eps hImpl fImpl := by simp [impl, MAC.Alg.sign, MAC.Alg.verify]

/-! ### The law of the tail -/

theorem frame3 (a c x : List Bool) : encodeTuple [a, c, x] =
    MultiTapeTM.frame a ++ (MultiTapeTM.frame c ++ MultiTapeTM.frame x) := by
  rw [Prog.encodeTuple_cons, Prog.encodeTuple_cons, Prog.encodeTuple_single]

theorem length_zOut_le (b : Bool) (m : ℕ) (x h y : List Bool) :
    (zOut b m x h y).length ≤ x.length + m + 1 := by
  cases b <;> simp [zOut, CarterWegman.length_addTag] <;> omega

/-- **The law of `⟨H⟩ ⨟ K ⨟ ⟨F⟩ ⨟ Z`** on `encodeTuple [a, c, x]`. -/
theorem run_tail (b : Bool) (a c x : List Bool) (ha : a.length ≤ Nb pM pF hashKeyLen eps hImpl fImpl)
    (hc : c.length ≤ Nb pM pF hashKeyLen eps hImpl fImpl)
    (hx : x.length ≤ pF.inLen + pF.outLen + 1) :
    (tailM pM pF hashKeyLen eps hImpl fImpl b).run (encodeTuple [a, c, x]) =
      ((Hm hImpl).run a).bind fun wH => ((Fm fImpl).run c).map fun wF =>
        encodeTuple [zOut b pF.outLen x (StreamCipher.dec1 wH) (StreamCipher.dec1 wF)] := by
  set N := Nb pM pF hashKeyLen eps hImpl fImpl with hN
  set n := nn pM pF hashKeyLen eps hImpl fImpl with hn
  have hn8 : n = 8 * N := rfl
  have hNdef : N = 2 * ((pwM pM).length + (pwH pM pF hashKeyLen eps).length + (pwF pF).length +
      pM.keyLen + hashKeyLen + (encFinset pM.msgLens).length + pF.inLen + pF.outLen +
      (Hm hImpl).time + (Fm fImpl).time) + 10 := rfl
  rw [tailM, Machine.run_andThenLin, frame3, Carry.run_onFirst _ n a _ (by
    simp only [List.length_append, Prog.length_frame]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wH hwH
  have hwl := length_le_time_of_mem _ _ _ hwH
  have hdl := length_dec1_le wH
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin, machK, run_machB_zero (shapeKC _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_KC wH _ _ N n (by omega) (by simp only [List.length_append, Prog.length_frame]; omega),
    PMF.pure_bind, Machine.run_andThenLin, List.append_assoc,
    Carry.run_onFirst _ n c _ (by simp only [List.length_append, Prog.length_frame]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro wF hwF
  have hfl := length_le_time_of_mem _ _ _ hwF
  have hz := length_zOut_le b pF.outLen x (StreamCipher.dec1 wH) (StreamCipher.dec1 wF)
  simp only [Function.comp_apply]
  rw [machZ, ← List.append_assoc, run_machB_zero (shapeZ _ _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_Z b pF.outLen wF x (StreamCipher.dec1 wH) [] N n (by omega) (by omega) (by omega)
      (by omega)]

/-- With a forged value of `m + 1` bits the verdict is `reject`, whatever the sub-machines do. -/
theorem run_tail_rep (a c : List Bool) (ha : a.length ≤ Nb pM pF hashKeyLen eps hImpl fImpl)
    (hc : c.length ≤ Nb pM pF hashKeyLen eps hImpl fImpl) :
    (tailM pM pF hashKeyLen eps hImpl fImpl true).run
        (encodeTuple [a, c, List.replicate (pF.outLen + 1) false]) =
      PMF.pure (encodeTuple [[false]]) := by
  rw [run_tail pM pF hashKeyLen eps hImpl fImpl true a c _ ha hc (by simp)]
  have hz : ∀ h y : List Bool,
      zOut true pF.outLen (List.replicate (pF.outLen + 1) false) h y = [false] := by
    intro h y
    simp only [zOut, if_true, List.cons.injEq, and_true, decide_eq_false_iff_not]
    intro he
    have := congrArg List.length he
    rw [CarterWegman.length_addTag, List.length_replicate] at this
    omega
  simp only [hz, EtMM.map_fun_const, PMF.bind_const]

end Params

/-! ### The laws -/

section Laws

variable {pM : MAC.Params} {pF : PRF.Params} {hashKeyLen : ℕ} {eps : ℚ} {hImpl : Impl UHF.sig}
  {fImpl : Impl PRF.sig}

theorem len_tuple4 (a b c d : List Bool) :
    (encodeTuple [a, b, c, d]).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * d.length + 4 := by
  rw [Glue.length_encodeTuple]; simp; ring

theorem len_pwM : (pwM pM).length = 2 * pM.secBits + 2 * pM.keyLen +
    2 * (encFinset pM.msgLens).length + 3 := by
  rw [pwM, MAC.paramsWord, len_tuple3]; simp [unary]

/-- **`S` has the law of `I_CW`.** -/
theorem law_sign (k x : List Bool) (hk : k.length = pM.keyLen) (hx : MAC.IsMsg pM x) :
    MAC.sign pM (impl pM pF hashKeyLen eps hImpl fImpl) k x =
      CarterWegman.signWith pF.inLen pF.outLen
        (CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl
          (k.take hashKeyLen)) (PRF.eval pF fImpl (k.drop hashKeyLen)) x := by
  have hxL : x.length ≤ (encFinset pM.msgLens).length := le_length_encFinset hx
  have hNdef : Nb pM pF hashKeyLen eps hImpl fImpl = 2 * ((pwM pM).length +
      (pwH pM pF hashKeyLen eps).length + (pwF pF).length + pM.keyLen + hashKeyLen +
      (encFinset pM.msgLens).length + pF.inLen + pF.outLen + (Hm hImpl).time + (Fm fImpl).time)
      + 10 := rfl
  have hz : (encodeTuple [MAC.paramsWord pM, k, x]).length ≤ L1 pM := by
    rw [len_tuple3, L1, pwM]; omega
  have hkt : (k.take hashKeyLen).length ≤ pM.keyLen := by rw [List.length_take]; omega
  have hkd : (k.drop hashKeyLen).length ≤ pM.keyLen := by rw [List.length_drop]; omega
  rw [MAC.sign, Glue.out1_eq_map _ _ rfl, machine_sign, signM, Machine.run_andThenLin, machA,
    Glue.run_randM _ _ hz, PMF.bind_map]
  unfold CarterWegman.signWith CarterWegman.hashK UHF.hash PRF.eval PRF.evalWith
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hrl : r.length = pF.inLen := BitString.length_of_mem_support_uniformList hr
  simp only [Function.comp_apply]
  rw [hS, show decodeArgs 3 (encodeTuple [MAC.paramsWord pM, k, x]) =
    some [MAC.paramsWord pM, k, x] from CPACipher.decodeArgs_encodeTuple [MAC.paramsWord pM, k, x]]
  dsimp only
  rw [run_tail pM pF hashKeyLen eps hImpl fImpl false _ _ r
    (by rw [len_tuple3, hNdef]; omega) (by rw [len_tuple3, hNdef]; omega) (by omega)]
  rw [Glue.out1_eq_map _ _ rfl, Glue.out1_eq_map _ _ rfl, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun wH => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  congr 1
  funext wF
  simp [zOut, PRFMAC.dec1_encodeTuple_single, pwH, pwF]

/-- **`V` has the law of `I_CW`.** -/
theorem law_accepts (k x t : List Bool) (hk : k.length = pM.keyLen) (hx : MAC.IsMsg pM x) :
    MAC.accepts pM (impl pM pF hashKeyLen eps hImpl fImpl) k x t =
      CarterWegman.accWith pF.inLen pF.outLen
        (CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl
          (k.take hashKeyLen)) (PRF.eval pF fImpl (k.drop hashKeyLen)) x t := by
  have hxL : x.length ≤ (encFinset pM.msgLens).length := le_length_encFinset hx
  have hNdef : Nb pM pF hashKeyLen eps hImpl fImpl = 2 * ((pwM pM).length +
      (pwH pM pF hashKeyLen eps).length + (pwF pF).length + pM.keyLen + hashKeyLen +
      (encFinset pM.msgLens).length + pF.inLen + pF.outLen + (Hm hImpl).time + (Fm fImpl).time)
      + 10 := rfl
  have hkt : (k.take hashKeyLen).length ≤ pM.keyLen := by rw [List.length_take]; omega
  have hkd : (k.drop hashKeyLen).length ≤ pM.keyLen := by rw [List.length_drop]; omega
  have htt : (t.take pF.inLen).length ≤ pF.inLen := List.length_take_le _ _
  have hdec : decodeArgs 4 (encodeTuple [MAC.paramsWord pM, k, x, t]) =
      some [MAC.paramsWord pM, k, x, t] :=
    CPACipher.decodeArgs_encodeTuple [MAC.paramsWord pM, k, x, t]
  rw [MAC.accepts, MAC.verify, Glue.out1_eq_map _ _ rfl, machine_verify, verM,
    Machine.run_andThenLin, machAV, Glue.run_fixM, PMF.pure_bind]
  unfold CarterWegman.accWith
  by_cases ht : t.length = pF.inLen + pF.outLen
  · rw [if_pos ht, Glue.cut, if_pos (by rw [len_tuple4, LV, L1, pwM]; omega), hV, hdec]
    dsimp only
    rw [vW, if_pos ht]
    rw [run_tail pM pF hashKeyLen eps hImpl fImpl true _ _ _
      (by rw [len_tuple3, hNdef]; omega) (by rw [len_tuple3, hNdef]; omega)
      (by rw [List.length_drop]; omega)]
    unfold CarterWegman.hashK UHF.hash PRF.eval PRF.evalWith
    rw [Glue.out1_eq_map _ _ rfl, Glue.out1_eq_map _ _ rfl, PMF.map_bind, PMF.map_bind,
      PMF.bind_map]
    refine congrArg _ (funext fun wH => ?_)
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext wF
    simp [zOut, PRFMAC.dec1_encodeTuple_single, MAC.Accepts, pwH, pwF]
  · rw [if_neg ht]
    have hcut : ∃ a c, a.length ≤ Nb pM pF hashKeyLen eps hImpl fImpl ∧
        c.length ≤ Nb pM pF hashKeyLen eps hImpl fImpl ∧
        Glue.cut (LV pM pF) (hV pM pF hashKeyLen eps) (dV pF)
          (encodeTuple [MAC.paramsWord pM, k, x, t]) =
          encodeTuple [a, c, List.replicate (pF.outLen + 1) false] := by
      unfold Glue.cut
      split_ifs
      · rw [hV, hdec]
        dsimp only
        rw [vW, if_neg ht]
        exact ⟨_, _, by rw [len_tuple3, hNdef]; omega, by rw [len_tuple3, hNdef]; omega, rfl⟩
      · exact ⟨[], [], by simp, by simp, rfl⟩
    obtain ⟨a, c, ha, hc, he⟩ := hcut
    rw [he, run_tail_rep pM pF hashKeyLen eps hImpl fImpl a c ha hc]
    simp [PRFMAC.dec1_encodeTuple_single, MAC.Accepts]

/-- **The implementation has the laws of `I_CW`.** -/
theorem isCWImpl : CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF
    hImpl fImpl (impl pM pF hashKeyLen eps hImpl fImpl) :=
  fun k hk x hx => ⟨law_sign k x hk hx, fun t => law_accepts k x t hk hx⟩

end Laws

/-! ### The cost -/

section CostSec

variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)
  (fImpl : Impl PRF.sig)

/-- The size parameter: the glue bound and the costs of the hash and the PRF. -/
def X : ℕ := Nb pM pF hashKeyLen eps hImpl fImpl + UHF.cost hImpl + PRF.cost fImpl

/-- The part of the glue bound fixed by the parameters. -/
def Pp : ℕ := 2 * ((pwM pM).length + (pwH pM pF hashKeyLen eps).length + (pwF pF).length +
    pM.keyLen + hashKeyLen + (encFinset pM.msgLens).length + pF.inLen + pF.outLen) + 10

/-- The constant of the tail. -/
def KT : ℕ := 500000 ^ 3 * KM ^ 2 * 15923000 ^ 2

variable {pM pF hashKeyLen eps hImpl fImpl}

theorem cost_pos : 1 ≤ UHF.cost hImpl + PRF.cost fImpl := by
  have := (hImpl.machine UHF.Alg.hash).one_le_cost
  unfold UHF.cost; unfold Machine.cost at this; omega

theorem Nb_le_X : Nb pM pF hashKeyLen eps hImpl fImpl ≤ X pM pF hashKeyLen eps hImpl fImpl := by
  unfold X; omega

theorem one_le_X : 1 ≤ X pM pF hashKeyLen eps hImpl fImpl := by
  have := cost_pos (hImpl := hImpl) (fImpl := fImpl); unfold X; omega

theorem X_le : X pM pF hashKeyLen eps hImpl fImpl ≤
    (Pp pM pF hashKeyLen eps + 3) * (UHF.cost hImpl + PRF.cost fImpl) := by
  have hc := cost_pos (hImpl := hImpl) (fImpl := fImpl)
  have hH : (Hm hImpl).time ≤ UHF.cost hImpl := by unfold UHF.cost Hm; omega
  have hF : (Fm fImpl).time ≤ PRF.cost fImpl := by unfold PRF.cost Fm; omega
  have h1 : X pM pF hashKeyLen eps hImpl fImpl ≤
      Pp pM pF hashKeyLen eps + 3 * (UHF.cost hImpl + PRF.cost fImpl) := by
    simp only [X, Nb, Pp]; omega
  nlinarith

theorem cost_machK :
    (machK pM pF hashKeyLen eps hImpl fImpl).cost ≤ KM * X pM pF hashKeyLen eps hImpl fImpl ^ 4 := by
  have hX1 := one_le_X (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  have hNb := Nb_le_X (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  refine machCost (shapeKC _ _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postKC, pcount, pcount_frmN, pcount_moveN, nn]; omega

theorem cost_machZ (b : Bool) :
    (machZ pM pF hashKeyLen eps hImpl fImpl b).cost ≤
      KM * X pM pF hashKeyLen eps hImpl fImpl ^ 4 := by
  have hX1 := one_le_X (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  have hNb := Nb_le_X (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  have hm : pF.outLen ≤ Nb pM pF hashKeyLen eps hImpl fImpl := by simp only [Nb]; omega
  have hp := pcount_postZ_le b pF.outLen (Nb pM pF hashKeyLen eps hImpl fImpl)
    (nn pM pF hashKeyLen eps hImpl fImpl)
  refine machCost (shapeZ _ _ _ _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [nn] at hp ⊢; omega

theorem cost_sub {M : Machine} (h : M.cost ≤ UHF.cost hImpl + PRF.cost fImpl) :
    (Carry.onFirst M (nn pM pF hashKeyLen eps hImpl fImpl)).cost ≤
      15923000 * X pM pF hashKeyLen eps hImpl fImpl ^ 2 := by
  have hX1 := one_le_X (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  have hNb := Nb_le_X (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  exact onFirstCost _ _ _ hX1 (h.trans (by unfold X; omega)) (by simp only [nn]; omega)

theorem cost_tailM (b : Bool) :
    (tailM pM pF hashKeyLen eps hImpl fImpl b).cost ≤
      KT * X pM pF hashKeyLen eps hImpl fImpl ^ 12 := by
  have hH : (Hm hImpl).cost ≤ UHF.cost hImpl + PRF.cost fImpl := by
    unfold UHF.cost Machine.cost Hm; omega
  have hF : (Fm fImpl).cost ≤ UHF.cost hImpl + PRF.cost fImpl := by
    unfold PRF.cost Machine.cost Fm; omega
  exact EtMM.chainCost4 _ _ _ _ _ (cost_sub (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen)
    (eps := eps) hH) cost_machK (cost_sub (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen)
    (eps := eps) hF) (cost_machZ b)

/-- The constant of the cost bound. -/
noncomputable def costK (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) : ℕ :=
  (500000 * (machA pM pF hashKeyLen eps).cost * KT + 500000 * (machAV pM pF hashKeyLen eps).cost * KT) *
    (Pp pM pF hashKeyLen eps + 3) ^ 12

/-- **The cost of the implementation** is at most `costK · (UHF.cost H + PRF.cost F)^12`. -/
theorem cost_le :
    MAC.cost (impl pM pF hashKeyLen eps hImpl fImpl) ≤
      costK pM pF hashKeyLen eps * (UHF.cost hImpl + PRF.cost fImpl) ^ 12 := by
  have cS : (signM pM pF hashKeyLen eps hImpl fImpl).cost ≤
      500000 * (machA pM pF hashKeyLen eps).cost * (KT * X pM pF hashKeyLen eps hImpl fImpl ^ 12) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_left _ (cost_tailM false))
  have cV : (verM pM pF hashKeyLen eps hImpl fImpl).cost ≤
      500000 * (machAV pM pF hashKeyLen eps).cost * (KT * X pM pF hashKeyLen eps hImpl fImpl ^ 12) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_left _ (cost_tailM true))
  have hXl := X_le (pM := pM) (pF := pF) (hashKeyLen := hashKeyLen) (eps := eps)
    (hImpl := hImpl) (fImpl := fImpl)
  have hX12 : X pM pF hashKeyLen eps hImpl fImpl ^ 12 ≤
      (Pp pM pF hashKeyLen eps + 3) ^ 12 * (UHF.cost hImpl + PRF.cost fImpl) ^ 12 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hXl 12
  have hsum : MAC.cost (impl pM pF hashKeyLen eps hImpl fImpl) =
      (signM pM pF hashKeyLen eps hImpl fImpl).cost + (verM pM pF hashKeyLen eps hImpl fImpl).cost := by
    unfold MAC.cost Machine.cost
    rw [machine_sign, machine_verify]
    ring
  rw [hsum, costK]
  set A := 500000 * (machA pM pF hashKeyLen eps).cost
  set B := 500000 * (machAV pM pF hashKeyLen eps).cost
  calc (signM pM pF hashKeyLen eps hImpl fImpl).cost + (verM pM pF hashKeyLen eps hImpl fImpl).cost
      ≤ A * (KT * X pM pF hashKeyLen eps hImpl fImpl ^ 12) +
          B * (KT * X pM pF hashKeyLen eps hImpl fImpl ^ 12) := Nat.add_le_add cS cV
    _ = (A * KT + B * KT) * X pM pF hashKeyLen eps hImpl fImpl ^ 12 := by ring
    _ ≤ (A * KT + B * KT) * ((Pp pM pF hashKeyLen eps + 3) ^ 12 *
          (UHF.cost hImpl + PRF.cost fImpl) ^ 12) := Nat.mul_le_mul_left _ hX12
    _ = (A * KT + B * KT) * (Pp pM pF hashKeyLen eps + 3) ^ 12 *
          (UHF.cost hImpl + PRF.cost fImpl) ^ 12 := by ring

end CostSec

/-- **Carter–Wegman machines exist** (`Foundations.CarterWegman.impl_exists_poly`, degree `12`):
for all `H` and `F`, a MAC implementation with the laws of `I_CW` and cost at most
`C · (UHF.cost H + PRF.cost F)^12`, `C` depending only on `pM, pF, κ_H, ε`. -/
theorem impl_exists_poly (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) :
    ∃ C d : ℕ, ∀ (hImpl : Impl UHF.sig) (fImpl : Impl PRF.sig), ∃ impl : Impl MAC.sig,
      CarterWegman.IsCWImpl pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl ∧
        MAC.cost impl ≤ C * (UHF.cost hImpl + PRF.cost fImpl) ^ d :=
  ⟨costK pM pF hashKeyLen eps, 12, fun hImpl fImpl =>
    ⟨impl pM pF hashKeyLen eps hImpl fImpl, isCWImpl, cost_le⟩⟩

end Foundations.CWM
