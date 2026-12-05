import Definitions.Def_Foundations_ElGamal_Machines
import Definitions.Def_Foundations_Impl_EtM

/-!
# Encrypt-then-MAC as explicit machines

Boneh–Shoup (v0.6), Section 9.4.1 (pp. 367–368): `E_EtM((k_e, k_m), m) := c ←R E(k_e, m),
t ←R S(k_m, c), output (c, t)`; `D_EtM((k_e, k_m), (c, t)) := reject if V(k_m, c, t) = reject,
otherwise D(k_e, c)`. This file builds, for **any** cipher implementation `e` and **any** MAC
implementation `mac`, an implementation `impl e mac` of `Foundations.AECipher` at
`EtM.params λ pE pM` whose algorithms have the laws `EtM.IsEtMImpl` of
`Def_Foundations_Impl_EtM` (`isEtMImpl`), with `AE.cost ≤ K · (Cipher.cost e + MAC.cost mac)^16`
(`cost_le`), `K` depending only on `λ, pE, pM`. This proves `impl_exists_poly`, the corrected form
of the theorem node `Foundations.EtM.impl_exists` (whose bound `K · (…)^3` is out of reach of the
multiplicative composition bounds, see *Cost*).

## The machines

`E = A ⨟ ⟨E_s⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z` and `D = P ⨟ ⟨V⟩ ⨟ G ⨟ ⟨D_s⟩ ⨟ Y` (`Machine.andThenLin`; `⟨M⟩ =
Carry.onFirst M nn` runs a sub-machine on the first frame and carries the rest along):

* `A` (`Glue.fixM`, a fixed machine: its input `encodeTuple [pw, k, m]` is at most `L₁` long for
  a message `m`): output `encodeTuple [encodeTuple [pwE, k_e, m], k_m]`, `k_e`, `k_m` the first
  `ℓ_e` and the last bits of `k`;
* `K`: on `frame w_E ++ frame k_m`, `c := dec1 w_E`, output
  `frame (encodeTuple [pwM, k_m, c]) ++ frame c` (`out_KE`);
* `Z` (ElGamal's `E` output glue `ElG.postZE`): on `frame w_S ++ frame c`, output
  `encodeTuple [encodeTuple [c, dec1 w_S]]`;
* `P` (the parser, a bounded-loader tape program: `run_setupP`, `out_postP`): on `encodeTuple [pw, k, w]` (only the
  first `nn + 1` bits are loaded), skip `pw`, read `k`, split it; if the rest of the input is at
  most `2N − 1` bits long, read the frame of `w`, parse `w` as a pair `encodeTuple [c, t]`
  (`pairP`: parse two frames from a copy, re-frame and compare with `w`), check
  `|c| ∈ msgLens` (`msgChk`: `(c ++ [1]).drop l = [1]` for each `l`) and `|t| ≤ tagCap`
  (`t.drop tagCap = []`); the flag `F` is the conjunction. Output
  `frame (encodeTuple [pwM, k_m, c, t]) ++ frame k_e ++ frame c ++ frame F` (with `c = t = []`
  unless `F`; `F` is `[1]` or the empty word, `flagW`). An input longer than the loaded prefix has a rest longer than `2N − 1` bits, so it
  is rejected (`parseW` is `none` for it).
* `G`: on `frame w_V ++ frame k_e ++ frame c ++ frame F`, `acc := F ∧ dec1 w_V = [1]`, output
  `frame (encodeTuple [pwE, k_e, c]) ++ frame [acc]` (`out_G`);
* `Y`: on `frame w_D ++ frame [acc]`, output `encodeTuple [[acc], m]` with `m = dec1 w_D` if `acc`
  and `m = []` otherwise (`out_Y`).

`V` and `D_s` always run; when the verdict is `reject` their outputs are ignored, so the law is
the point mass `([false], [])` (`PMF.bind_const`). `D` is deterministic (`deterministic_decM`).
`run_encM`, `run_decM` give the output laws, `law_enc`, `law_dec` the laws of `AE.enc`, `AE.dec`
(`decLaw_eq` writes `EtM.decLaw` on the parse `parseW`), and `isEtMImpl` is `EtM.IsEtMImpl`.

## Cost

Each tape-program stage costs at most `KM · X^4` (`ElG.machCost`, `cost_machP`, …), each
sub-machine call at most `15923000 · X^2` (`ElG.onFirstCost`, `cost_sub`), the fixed machine `A`
a constant, and `andThenLin` multiplies costs (`cost ≤ 500000 · cost₁ · cost₂`), so `E` costs at
most `500000 · cost A · K₄ · X^12` (`chainCost4`) and `D` at most `KE · X^16` (`ElG.chainCost`),
with `X = Nb + Cipher.cost e + MAC.cost mac ≤ (Pp + 3) · (Cipher.cost e + MAC.cost mac)` (`X_le`;
`Pp` depends only on `λ, pE, pM`). The degree `16` (not `3`) comes from the multiplicative cost
bound of `Machine.andThenLin` over five stages, as for ElGamal; the constants are not optimized.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.EtMM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM
open scoped ENNReal

/-! ### Words and bounds -/

section Params

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- The parameters word of the AE scheme. -/
def pwA : List Bool := Cipher.paramsWord (EtM.params secBits pE pM)
/-- The parameters word of the cipher. -/
def pwE : List Bool := Cipher.paramsWord pE
/-- The parameters word of the MAC. -/
def pwM : List Bool := MAC.paramsWord pM

/-- The bound on the variable-length words the glue handles. -/
def Nb : ℕ :=
  2 * ((pwA secBits pE pM).length + (pwE pE).length + (pwM pM).length + pE.keyLen + pM.keyLen +
    (encFinset pE.msgLens).length + (encFinset pM.msgLens).length +
    (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time +
    (mac.machine MAC.Alg.sign).time + (mac.machine MAC.Alg.verify).time) + 10

/-- The bound on the inputs of the stages. -/
def nn : ℕ := 8 * Nb secBits pE pM e mac

/-- The bound on the input of `A`. -/
def L1 : ℕ := 2 * (pwA secBits pE pM).length + 2 * (pE.keyLen + pM.keyLen) +
  2 * (encFinset pE.msgLens).length + 3

/-- The function of `A`. -/
noncomputable def hA (x : List Bool) : List Bool :=
  match decodeArgs 3 x with
  | some [_, k, m] => encodeTuple [encodeTuple [pwE pE, k.take pE.keyLen, m], k.drop pE.keyLen]
  | _ => []

end Params

/-! ### The glue `K` -/

/-- Read `w_E` (decoded onto `22`) and `k_m` (onto `28`). -/
def setupKE (N : ℕ) : Prog 42 := setupZ N ⨾ rdN 28 0 27 N

/-- Output `frame (encodeTuple [pw, k_m, c]) ++ frame c`. -/
def postKE (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 28 N ⨾ .prim (.copy 31 22) ⨾ frmN 30 22 N ⨾
    frmN 1 30 nn ⨾ frmN 1 31 N

/-- **The glue between `E_s` and `S`**: on `frame w_E ++ frame k_m`, output
`frame (encodeTuple [pw, k_m, dec1 w_E]) ++ frame (dec1 w_E)`. -/
theorem out_KE (pw we km u : List Bool) (N nn : ℕ) (hw : we.length < N) (hm : km.length < N)
    (hC : (encodeTuple [pw, km, StreamCipher.dec1 we]).length ≤ nn) :
    run (postKE pw N nn) (run coreT (run (setupKE N) (Function.update (inputStore 0
      (MultiTapeTM.frame we ++ MultiTapeTM.frame km)) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, km, StreamCipher.dec1 we]) ++
        MultiTapeTM.frame (StreamCipher.dec1 we) := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame we ++ MultiTapeTM.frame km)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N we (MultiTapeTM.frame km) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have hdl := (length_dec1_le we).trans hw.le
  rw [setupKE, run_seq, ← hs1, coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) km [] N s1
    (by rw [z0, List.append_nil])
    (by rw [zo 27 (by decide) (by decide)]; exact hb0 27 (by decide) (by decide)) hm]
  have e28 : s1 28 = [] := by rw [zo 28 (by decide) (by decide)]; exact hb0 28 (by decide) (by decide)
  have e30 : s1 30 = [] := by rw [zo 30 (by decide) (by decide)]; exact hb0 30 (by decide) (by decide)
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ km)) 0 [] with hs2
  simp only [postKE, run_seq]
  rw [run_emitW]
  set s3 := Function.update s2 30 (s2 30 ++ MultiTapeTM.frame pw) with hs3
  rw [run_frmN (o := 30) (a := 28) (by decide) N s3 (by simp [hs3, hs2, e28]; omega)]
  set s4 := Function.update (Function.update s3 30 (s3 30 ++ MultiTapeTM.frame (s3 28))) 28 []
    with hs4
  rw [run_prim]
  set s5 := Prim.apply (.copy 31 22) s4 with hs5
  have e522 : s5 22 = StreamCipher.dec1 we := by
    simp [hs5, Prim.apply, hs4, hs3, hs2, z22]
  rw [run_frmN (o := 30) (a := 22) (by decide) N s5 (by rw [e522]; exact hdl)]
  set s6 := Function.update (Function.update s5 30 (s5 30 ++ MultiTapeTM.frame (s5 22))) 22 []
    with hs6
  have e630 : s6 30 = encodeTuple [pw, km, StreamCipher.dec1 we] := by
    simp [hs6, hs5, Prim.apply, hs4, hs3, hs2, e28, e30, z22, Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s6 (by rw [e630]; exact hC)]
  set s7 := Function.update (Function.update s6 1 (s6 1 ++ MultiTapeTM.frame (s6 30))) 30 []
    with hs7
  have e731 : s7 31 = StreamCipher.dec1 we := by
    simp [hs7, hs6, hs5, Prim.apply, hs4, hs3, hs2, z22]
  rw [run_frmN (o := 1) (a := 31) (by decide) N s7 (by rw [e731]; exact hdl)]
  have e71 : s7 1 = MultiTapeTM.frame (encodeTuple [pw, km, StreamCipher.dec1 we]) := by
    rw [← e630]
    simp [hs7, hs6, hs5, Prim.apply, hs4, hs3, hs2, e1]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 31 by decide), Function.update_self]
  rw [e71, e731]

theorem lf_setupKE (N : ℕ) : (setupKE N).LoopFree := ⟨lf_setupZ N, lf_rdN _ _ _ _⟩
theorem cf_setupKE (N : ℕ) : (setupKE N).CoinFree := cf_seq (cf_setupZ N) (cf_rdN _ _ _ _)
theorem lf_postKE (pw : List Bool) (N nn : ℕ) : (postKE pw N nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_frmN _ _ _, trivial, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_postKE (pw : List Bool) (N nn : ℕ) : (postKE pw N nn).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_prim _) (cf_seq (cf_frmN _ _ _)
    (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _)))))
theorem shapeKE (pw : List Bool) (N nn : ℕ) : Shape 0 (setupKE N) coreT (postKE pw N nn)
    (3 * 0 + 1 + pcount (setupKE N)) (pcount (postKE pw N nn)) :=
  shapeT (lf_setupKE N) (cf_setupKE N) (lf_postKE pw N nn) (cf_postKE pw N nn)

/-! ### The machine of `E` -/

section EncMachine

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- `A`: the fixed first stage of `E`. -/
noncomputable def machA : Machine := Glue.fixM (L1 secBits pE pM) (hA pE) []

/-- `K`: the glue between `E_s` and `S`. -/
noncomputable def machK : Machine :=
  machB 0 (setupKE (Nb secBits pE pM e mac)) coreT
    (postKE (pwM pM) (Nb secBits pE pM e mac) (nn secBits pE pM e mac)) (nn secBits pE pM e mac)

/-- `Z`: the output glue of `E`. -/
noncomputable def machZ : Machine :=
  machB 0 (setupZ (Nb secBits pE pM e mac)) coreT
    (postZE (Nb secBits pE pM e mac) (nn secBits pE pM e mac)) (nn secBits pE pM e mac)

/-- **`E_EtM`**: `A`, `E_s` with `k_m` carried along, `K`, `S` with `c` carried along, `Z`. -/
noncomputable def encM : Machine :=
  (machA secBits pE pM).andThenLin
    ((Carry.onFirst (e.machine Cipher.Alg.enc) (nn secBits pE pM e mac)).andThenLin
      ((machK secBits pE pM e mac).andThenLin
        ((Carry.onFirst (mac.machine MAC.Alg.sign) (nn secBits pE pM e mac)).andThenLin
          (machZ secBits pE pM e mac))))

variable {secBits pE pM}

theorem len_pwM : (pwM pM).length = 2 * pM.secBits + 2 * pM.keyLen +
    2 * (encFinset pM.msgLens).length + 3 := by
  rw [pwM, MAC.paramsWord, len_tuple3]; simp [unary]

theorem len_pwE : (pwE pE).length = 2 * pE.secBits + 2 * pE.keyLen +
    2 * (encFinset pE.msgLens).length + 3 := by
  rw [pwE, Cipher.paramsWord, len_tuple3]; simp [unary]

theorem hA_eq (pw ke km m : List Bool) (hke : ke.length = pE.keyLen) :
    hA pE (encodeTuple [pw, ke ++ km, m]) =
      encodeTuple [encodeTuple [pwE pE, ke, m], km] := by
  rw [hA, show decodeArgs 3 (encodeTuple [pw, ke ++ km, m]) = some [pw, ke ++ km, m] from
    CPACipher.decodeArgs_encodeTuple [pw, ke ++ km, m]]
  dsimp only
  rw [List.take_left' hke, List.drop_left' hke]

/-- **The output law of `E_EtM`** on `encodeTuple [pwA, k_e ++ k_m, m]`. -/
theorem run_encM (ke km m : List Bool) (hke : ke.length = pE.keyLen)
    (hkm : km.length = pM.keyLen) (hm : Cipher.IsMsg pE m) :
    (encM secBits pE pM e mac).run (encodeTuple [pwA secBits pE pM, ke ++ km, m]) =
      ((e.machine Cipher.Alg.enc).run (encodeTuple [pwE pE, ke, m])).bind fun we =>
        ((mac.machine MAC.Alg.sign).run (encodeTuple [pwM pM, km, StreamCipher.dec1 we])).map
          fun wt => encodeTuple [encodeTuple [StreamCipher.dec1 we, StreamCipher.dec1 wt]] := by
  set N := Nb secBits pE pM e mac with hN
  set n := nn secBits pE pM e mac with hn
  have hn8 : n = 8 * N := rfl
  have hNdef : N = 2 * ((pwA secBits pE pM).length + (pwE pE).length + (pwM pM).length +
      pE.keyLen + pM.keyLen + (encFinset pE.msgLens).length + (encFinset pM.msgLens).length +
      (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time +
      (mac.machine MAC.Alg.sign).time + (mac.machine MAC.Alg.verify).time) + 10 := rfl
  have hmL : m.length ≤ (encFinset pE.msgLens).length := le_length_encFinset hm
  have hx : (encodeTuple [pwA secBits pE pM, ke ++ km, m]).length ≤ L1 secBits pE pM := by
    rw [len_tuple3, L1, List.length_append]; omega
  rw [encM, Machine.run_andThenLin, machA, Glue.run_fixM_of_le _ _ hx, PMF.pure_bind,
    hA_eq _ ke km m hke]
  set Ein := encodeTuple [pwE pE, ke, m] with hEin
  have hEl : Ein.length ≤ N := by rw [hEin, len_tuple3]; omega
  rw [Machine.run_andThenLin, Prog.encodeTuple_cons, Prog.encodeTuple_single,
    Carry.run_onFirst _ n Ein _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro we hwe
  have hwl := length_le_time_of_mem _ _ _ hwe
  have hdl := length_dec1_le we
  simp only [Function.comp_apply]
  set Sin := encodeTuple [pwM pM, km, StreamCipher.dec1 we] with hSin
  have hSl : Sin.length ≤ N := by rw [hSin, len_tuple3]; omega
  rw [Machine.run_andThenLin, machK, run_machB_zero (shapeKE _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_KE _ we km _ N n (by omega) (by omega) (le_trans hSl (by omega)), PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n Sin _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro wt hwt
  have htl := length_le_time_of_mem _ _ _ hwt
  have htd := length_dec1_le wt
  simp only [Function.comp_apply]
  rw [machZ, run_machB_zero (shapeZE _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_ZE wt (StreamCipher.dec1 we) [] N n (by omega) (by rw [Prog.length_frame]; omega)
      (by rw [len_tuple2]; omega)]

end EncMachine

/-! ### The parser `P` of `D` -/

/-- **The pair `D_EtM` goes on with**: `w = encodeTuple [c, t]` with `|c| ∈ lens` and `|t| ≤ T₀`. -/
noncomputable def parseW (T0 : ℕ) (lens : Finset ℕ) (w : List Bool) :
    Option (List Bool × List Bool) :=
  match decodeArgs 2 w with
  | some [c, t] => if c.length ∈ lens ∧ t.length ≤ T0 then some (c, t) else none
  | _ => none

theorem drop_snoc_true (c : List Bool) (l : ℕ) : (c ++ [true]).drop l = [true] ↔ c.length = l := by
  constructor
  · intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_append, List.length_singleton] at this
    omega
  · rintro rfl; simp

theorem dropN_preserves {x j : Fin 42} (h : j ≠ x) : ∀ n, (NumberKit.dropN x n).Preserves j
  | 0 => by simp [NumberKit.dropN, Prog.nop, Preserves, Prim.writes, h]
  | n + 1 => ⟨by simp [Preserves, Prim.writes, h], dropN_preserves h n⟩

theorem emitW_preserves {o j : Fin 42} (h : j ≠ o) : ∀ C, (emitW o C).Preserves j
  | [] => by simp [emitW, Prog.nop, Preserves, Prim.writes, h]
  | b :: C => ⟨by simp [Preserves, Prim.writes, h], emitW_preserves h C⟩

/-- Parse `w` (tape `14`) as two frames `c'` (onto `16`), `t'` (onto `17`) from a copy, re-frame them
and compare with `w` (flag `23`). -/
def pairP (N : ℕ) : Prog 42 :=
  .prim (.copy 15 14) ⨾ rdLoop 16 15 21 N ⨾ .prim (.clear 21) ⨾ rdLoop 17 15 21 N ⨾
    .prim (.clear 21) ⨾ .prim (.copy 18 16) ⨾ .prim (.copy 20 17) ⨾ frmN 22 18 N ⨾
    frmN 22 20 N ⨾ .prim (.eq 14 22 23)

theorem lf_pairP (N : ℕ) : (pairP N).LoopFree :=
  ⟨trivial, lf_rdLoop _ _ _ _, trivial, lf_rdLoop _ _ _ _, trivial, trivial, trivial, lf_frmN _ _ _,
    lf_frmN _ _ _, trivial⟩

theorem pairP_preserves {j : Fin 42} (h15 : j ≠ 15) (h16 : j ≠ 16) (h17 : j ≠ 17) (h18 : j ≠ 18)
    (h20 : j ≠ 20) (h21 : j ≠ 21) (h22 : j ≠ 22) (h23 : j ≠ 23) (N : ℕ) : (pairP N).Preserves j :=
  ⟨by simp [Preserves, Prim.writes, h15], rdLoop_preserves h16 h15 h21 N,
    by simp [Preserves, Prim.writes, h21], rdLoop_preserves h17 h15 h21 N,
    by simp [Preserves, Prim.writes, h21], by simp [Preserves, Prim.writes, h18],
    by simp [Preserves, Prim.writes, h20], frmN_preserves h22 h18 N, frmN_preserves h22 h20 N,
    by simp [Preserves, Prim.writes, h23]⟩

theorem run_pairP (N : ℕ) (s : Store 42) (h16 : s 16 = []) (h17 : s 17 = []) (h21 : s 21 = [])
    (h22 : s 22 = []) :
    (run (pairP N) s 16).length ≤ N ∧ (run (pairP N) s 17).length ≤ N ∧
    run (pairP N) s 23 = [decide (s 14 = MultiTapeTM.frame (run (pairP N) s 16) ++
      MultiTapeTM.frame (run (pairP N) s 17))] ∧
    (∀ c t, s 14 = MultiTapeTM.frame c ++ MultiTapeTM.frame t → c.length < N → t.length < N →
      run (pairP N) s 16 = c ∧ run (pairP N) s 17 = t) := by
  set s1 := Function.update s 15 (s 14) with hs1
  set s2 := run (rdLoop 16 15 21 N) s1 with hs2
  obtain ⟨e1, he1, hl1⟩ := rdLoop_append (o := (16 : Fin 42)) (x := 15) (d := 21)
    (by decide) (by decide) N s1
  have e2_16 : s2 16 = e1 := by rw [hs2, he1]; simp [hs1, h16]
  have e2_17 : s2 17 = [] := by
    rw [hs2, run_of_preserves _ (lf_rdLoop _ _ _ N)
      (rdLoop_preserves (by decide) (by decide) (by decide) N)]
    simp [hs1, h17]
  have e2_14 : s2 14 = s 14 := by
    rw [hs2, run_of_preserves _ (lf_rdLoop _ _ _ N)
      (rdLoop_preserves (by decide) (by decide) (by decide) N)]
    simp [hs1]
  have e2_22 : s2 22 = [] := by
    rw [hs2, run_of_preserves _ (lf_rdLoop _ _ _ N)
      (rdLoop_preserves (by decide) (by decide) (by decide) N)]
    simp [hs1, h22]
  set s3 := Function.update s2 21 [] with hs3
  set s4 := run (rdLoop 17 15 21 N) s3 with hs4
  obtain ⟨e2, he2, hl2⟩ := rdLoop_append (o := (17 : Fin 42)) (x := 15) (d := 21)
    (by decide) (by decide) N s3
  have p4 : ∀ j : Fin 42, j ≠ 17 → j ≠ 15 → j ≠ 21 → s4 j = s3 j := fun j a b c =>
    run_of_preserves _ (lf_rdLoop _ _ _ N) (rdLoop_preserves a b c N) s3
  have e4_17 : s4 17 = e2 := by rw [hs4, he2]; simp [hs3, e2_17]
  have e4_16 : s4 16 = e1 := by rw [p4 16 (by decide) (by decide) (by decide)]; simp [hs3, e2_16]
  have e4_14 : s4 14 = s 14 := by rw [p4 14 (by decide) (by decide) (by decide)]; simp [hs3, e2_14]
  have e4_22 : s4 22 = [] := by rw [p4 22 (by decide) (by decide) (by decide)]; simp [hs3, e2_22]
  set s7 := Function.update (Function.update (Function.update s4 21 []) 18 e1) 20 e2 with hs7
  have hrun : run (pairP N) s = Prim.apply (.eq 14 22 23) (run (frmN 22 20 N) (run (frmN 22 18 N)
      (Prim.apply (.copy 20 17) (Prim.apply (.copy 18 16) (Prim.apply (.clear 21) s4))))) := by
    simp only [pairP, run_seq, run_prim]; rfl
  have k7 : Prim.apply (.copy 20 17) (Prim.apply (.copy 18 16) (Prim.apply (.clear 21) s4)) = s7 := by
    simp [Prim.apply, hs7, e4_16, e4_17]
  rw [k7] at hrun
  rw [run_frmN (o := 22) (a := 18) (by decide) N s7 (by simp [hs7]; exact hl1)] at hrun
  set s8 := Function.update (Function.update s7 22 (s7 22 ++ MultiTapeTM.frame (s7 18))) 18 []
    with hs8
  rw [run_frmN (o := 22) (a := 20) (by decide) N s8 (by simp [hs8, hs7]; exact hl2)] at hrun
  have r16 : run (pairP N) s 16 = e1 := by rw [hrun]; simp [Prim.apply, hs8, hs7, e4_16]
  have r17 : run (pairP N) s 17 = e2 := by rw [hrun]; simp [Prim.apply, hs8, hs7, e4_17]
  have r23 : run (pairP N) s 23 = [decide (s 14 = MultiTapeTM.frame e1 ++ MultiTapeTM.frame e2)] := by
    rw [hrun]; simp [Prim.apply, hs8, hs7, e4_14, e4_22]
  rw [r16, r17, r23]
  refine ⟨hl1, hl2, rfl, fun c t hw hc ht => ?_⟩
  have hr2 := run_rdLoop (o := (16 : Fin 42)) (x := 15) (d := 21) (by decide) (by decide) (by decide)
    c (MultiTapeTM.frame t) N s1 (by simp [hs1, hw]) (by simp [hs1, h21]) hc
  have ec : e1 = c := by
    rw [← e2_16, hs2, hr2]; simp [hs1, h16]
  have hr4 := run_rdLoop (o := (17 : Fin 42)) (x := 15) (d := 21) (by decide) (by decide) (by decide)
    t [] N s3 (by rw [hs3, hs2, hr2]; simp) (by simp [hs3]) ht
  have et : e2 = t := by
    rw [← e4_17, hs4, hr4]; simp [hs3, e2_17]
  exact ⟨ec, et⟩


/-- A flag as a word: `[1]` or the empty word. -/
def flagW (b : Bool) : List Bool := if b then [true] else []

@[simp] theorem hd_flagW (b : Bool) : hd (flagW b) = b := by cases b <;> rfl

/-- One length test: raise the flag `28` if `|c'| = l` (`c'` on `16`). -/
def msgBlk (l : ℕ) : Prog 42 :=
  .prim (.copy 25 16) ⨾ .prim (.snoc 25 true) ⨾ NumberKit.dropN 25 l ⨾ emitW 26 [true] ⨾
    .prim (.eq 25 26 27) ⨾ .ifBit 27 (.prim (.clear 28) ⨾ .prim (.snoc 28 true)) (Prog.nop 28) ⨾
    .prim (.clear 26)

/-- The length tests for all the lengths of `L`. -/
def msgChk : List ℕ → Prog 42
  | [] => Prog.nop 28
  | l :: L => msgBlk l ⨾ msgChk L

theorem run_msgBlk (l : ℕ) (s : Store 42) (b : Bool) (h26 : s 26 = []) (h28 : s 28 = flagW b) :
    run (msgBlk l) s 28 = flagW (b || decide ((s 16).length = l)) ∧ run (msgBlk l) s 26 = [] ∧
    ∀ j : Fin 42, j ≠ 25 → j ≠ 26 → j ≠ 27 → j ≠ 28 → run (msgBlk l) s j = s j := by
  by_cases hc : (s 16).length = l
  · have hdr := (drop_snoc_true (s 16) l).mpr hc
    refine ⟨?_, ?_, fun j h1 h2 h3 h4 => ?_⟩ <;>
      simp [msgBlk, run_ifBit, run_dropN, run_emitW, run_prim, Prim.apply, hdr, h26, flagW, hc,
        Function.update_apply, *]
  · have hdr : ¬ (s 16 ++ [true]).drop l = [true] := fun h => hc ((drop_snoc_true (s 16) l).mp h)
    refine ⟨?_, ?_, fun j h1 h2 h3 h4 => ?_⟩ <;>
      simp [msgBlk, run_ifBit, run_dropN, run_emitW, run_prim, Prim.apply, hdr, h26, flagW, hc,
        Function.update_apply, *]

theorem run_msgChk : ∀ (L : List ℕ) (s : Store 42) (b : Bool), s 26 = [] → s 28 = flagW b →
    run (msgChk L) s 28 = flagW (b || decide ((s 16).length ∈ L)) ∧ run (msgChk L) s 26 = [] ∧
    ∀ j : Fin 42, j ≠ 25 → j ≠ 26 → j ≠ 27 → j ≠ 28 → run (msgChk L) s j = s j
  | [], s, b, h26, h28 => by simp [msgChk, h28, h26]
  | l :: L, s, b, h26, h28 => by
    obtain ⟨a1, a2, a3⟩ := run_msgBlk l s b h26 h28
    obtain ⟨b1, b2, b3⟩ := run_msgChk L (run (msgBlk l) s) _ a2 a1
    have e16 : run (msgBlk l) s 16 = s 16 := a3 16 (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, by rw [msgChk, run_seq]; exact b2,
      fun j h1 h2 h3 h4 => by rw [msgChk, run_seq]; exact (b3 j h1 h2 h3 h4).trans (a3 j h1 h2 h3 h4)⟩
    rw [msgChk, run_seq, b1, e16]
    congr 1
    cases b <;> simp [List.mem_cons, eq_comm]

/-- The flag `13 := [1]` if the pair parsed (`23`), the length tests passed (`28`) and the tag is
short (`24` blank). -/
def flagP : Prog 42 :=
  .ifBit 23 (.ifBit 28 (.ifBlank 24 (.prim (.snoc 13 true)) (Prog.nop 13)) (Prog.nop 13))
    (Prog.nop 13)

theorem run_flagP (s : Store 42) (h13 : s 13 = []) :
    run flagP s 13 = flagW (hd (s 23) && hd (s 28) && decide (s 24 = [])) ∧
    ∀ j : Fin 42, j ≠ 13 → run flagP s j = s j := by
  simp only [flagP, run_ifBit, run_ifBlank]
  split_ifs <;> simp_all [run_prim, Prim.apply, flagW, Function.update_apply]

/-- Clear `c'`, `t'` unless the flag is raised. -/
def cleanP : Prog 42 := .ifBit 13 (Prog.nop 13) (.prim (.clear 16) ⨾ .prim (.clear 17))

theorem run_cleanP (s : Store 42) :
    run cleanP s 16 = (if hd (s 13) then s 16 else []) ∧
    run cleanP s 17 = (if hd (s 13) then s 17 else []) ∧
    ∀ j : Fin 42, j ≠ 16 → j ≠ 17 → run cleanP s j = s j := by
  simp only [cleanP, run_ifBit]
  split_ifs <;> simp_all [run_prim, Prim.apply, Function.update_apply]

/-- The parsing of `w` (its frame on tape `0`). -/
def parseP (N T0 : ℕ) (L : List ℕ) : Prog 42 :=
  rdN 14 0 21 N ⨾ pairP N ⨾ .prim (.copy 24 17) ⨾ NumberKit.dropN 24 T0 ⨾ msgChk L ⨾ flagP ⨾
    cleanP

theorem parseW_some {T0 : ℕ} {lens : Finset ℕ} {w c t : List Bool} :
    parseW T0 lens w = some (c, t) ↔
      w = encodeTuple [c, t] ∧ c.length ∈ lens ∧ t.length ≤ T0 := by
  constructor
  · intro h
    unfold parseW at h
    rcases hw : decodeArgs 2 w with _ | ⟨_ | ⟨c', _ | ⟨t', _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hw] at h <;>
      simp only [reduceCtorEq] at h
    split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨(EtM.decodeArgs_some hw).2.symm, hc⟩
  · rintro ⟨rfl, hc, ht⟩
    rw [parseW, EtM.decodeArgs_pair]
    simp [hc, ht]

theorem parseW_eq (T0 : ℕ) (lens : Finset ℕ) (w : List Bool) :
    parseW T0 lens w = none ∨ ∃ c t, parseW T0 lens w = some (c, t) := by
  rcases h : parseW T0 lens w with _ | ⟨c, t⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, t, rfl⟩

/-- The outputs of the parser: the flag, `c`, `t`. -/
def outF (r : Option (List Bool × List Bool)) : List Bool := flagW r.isSome
def outC (r : Option (List Bool × List Bool)) : List Bool := (r.getD ([], [])).1
def outT (r : Option (List Bool × List Bool)) : List Bool := (r.getD ([], [])).2

theorem run_parseP (N T0 : ℕ) (lens : Finset ℕ) (w : List Bool) (s : Store 42)
    (h0 : s 0 = MultiTapeTM.frame w) (hw : w.length < N)
    (hb : ∀ j : Fin 42, 13 ≤ j.val → j.val ≤ 28 → s j = []) :
    run (parseP N T0 (lens.sort (· ≤ ·))) s 13 = outF (parseW T0 lens w) ∧
    run (parseP N T0 (lens.sort (· ≤ ·))) s 16 = outC (parseW T0 lens w) ∧
    run (parseP N T0 (lens.sort (· ≤ ·))) s 17 = outT (parseW T0 lens w) ∧
    ∀ j : Fin 42, j ≠ 0 → (j.val < 13 ∨ 28 < j.val) → run (parseP N T0 (lens.sort (· ≤ ·))) s j = s j := by
  set L := lens.sort (· ≤ ·) with hL
  rw [parseP]
  simp only [run_seq]
  rw [run_rdN (o := 14) (x := 0) (d := 21) (by decide) (by decide) (by decide) w [] N s
    (by rw [h0, List.append_nil]) (hb 21 (by decide) (by decide)) hw]
  set s1 := Function.update (Function.update s 14 (s 14 ++ w)) 0 [] with hs1
  have e1 : ∀ j : Fin 42, j ≠ 14 → j ≠ 0 → s1 j = s j := by
    intro j a b; simp [hs1, a, b]
  have e114 : s1 14 = w := by simp [hs1, hb 14 (by decide) (by decide)]
  obtain ⟨hl16, hl17, h23, hex⟩ := run_pairP N s1
    (by rw [e1 16 (by decide) (by decide)]; exact hb 16 (by decide) (by decide))
    (by rw [e1 17 (by decide) (by decide)]; exact hb 17 (by decide) (by decide))
    (by rw [e1 21 (by decide) (by decide)]; exact hb 21 (by decide) (by decide))
    (by rw [e1 22 (by decide) (by decide)]; exact hb 22 (by decide) (by decide))
  set s2 := run (pairP N) s1 with hs2
  set c' := s2 16 with hc'
  set t' := s2 17 with ht'
  have p2 : ∀ j : Fin 42, j ≠ 15 → j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 20 → j ≠ 21 → j ≠ 22 →
      j ≠ 23 → s2 j = s1 j := fun j a b c d e f g h =>
    run_of_preserves _ (lf_pairP N) (pairP_preserves a b c d e f g h N) s1
  rw [e114] at h23 hex
  rw [run_prim, run_dropN]
  set s4 := Function.update (Prim.apply (.copy 24 17) s2) 24
    ((Prim.apply (.copy 24 17) s2 24).drop T0) with hs4
  have e4 : ∀ j : Fin 42, j ≠ 24 → s4 j = s2 j := by intro j a; simp [hs4, Prim.apply, a]
  have e424 : s4 24 = t'.drop T0 := by simp [hs4, Prim.apply, ht']
  have q26 : s4 26 = [] := by
    rw [e4 26 (by decide), p2 26 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e1 26 (by decide) (by decide)]
    exact hb 26 (by decide) (by decide)
  have q28 : s4 28 = flagW false := by
    rw [e4 28 (by decide), p2 28 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e1 28 (by decide) (by decide), flagW]
    exact hb 28 (by decide) (by decide)
  obtain ⟨m28, m26, mo⟩ := run_msgChk L s4 false q26 q28
  set s5 := run (msgChk L) s4 with hs5
  have e516 : s5 16 = c' := by
    rw [mo 16 (by decide) (by decide) (by decide) (by decide), e4 16 (by decide)]
  have e517 : s5 17 = t' := by
    rw [mo 17 (by decide) (by decide) (by decide) (by decide), e4 17 (by decide)]
  have e523 : s5 23 = [decide (w = MultiTapeTM.frame c' ++ MultiTapeTM.frame t')] := by
    rw [mo 23 (by decide) (by decide) (by decide) (by decide), e4 23 (by decide)]; exact h23
  have e524 : s5 24 = t'.drop T0 := by
    rw [mo 24 (by decide) (by decide) (by decide) (by decide), e424]
  have e513 : s5 13 = [] := by
    rw [mo 13 (by decide) (by decide) (by decide) (by decide), e4 13 (by decide),
      p2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), e1 13 (by decide) (by decide)]
    exact hb 13 (by decide) (by decide)
  obtain ⟨f13, fo⟩ := run_flagP s5 e513
  set s6 := run flagP s5 with hs6
  obtain ⟨g16, g17, go⟩ := run_cleanP s6
  set F := decide (w = MultiTapeTM.frame c' ++ MultiTapeTM.frame t') &&
    decide (c'.length ∈ L) && decide (t'.drop T0 = []) with hF
  have h613 : s6 13 = flagW F := by
    rw [f13, e523, m28, e524, e4 16 (by decide), ← hc']; simp [hF]
  -- the parse
  have hpar : parseW T0 lens w = if F then some (c', t') else none := by
    by_cases hFt : F = true
    · rw [if_pos hFt]
      simp only [hF, Bool.and_eq_true, decide_eq_true_eq] at hFt
      obtain ⟨⟨hw', hcl⟩, htl⟩ := hFt
      refine parseW_some.mpr ⟨?_, (Finset.mem_sort _).mp hcl, ?_⟩
      · rw [hw', Prog.encodeTuple_cons, Prog.encodeTuple_single]
      · rw [List.drop_eq_nil_iff] at htl; exact htl
    · rw [if_neg hFt]
      rcases parseW_eq T0 lens w with hn | ⟨c, t, hct⟩
      · exact hn
      · exfalso
        obtain ⟨hwct, hcm, htm⟩ := parseW_some.mp hct
        have hwl := congrArg List.length hwct
        rw [len_tuple2] at hwl
        have hwf : w = MultiTapeTM.frame c ++ MultiTapeTM.frame t := by
          rw [hwct, Prog.encodeTuple_cons, Prog.encodeTuple_single]
        obtain ⟨hcc, htt⟩ := hex c t hwf (by omega) (by omega)
        apply hFt
        simp only [hF, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by rw [hcc, htt]; exact hwf, by rw [hcc]; exact (Finset.mem_sort _).mpr hcm⟩, ?_⟩
        rw [htt, List.drop_eq_nil_iff]; exact htm
  refine ⟨?_, ?_, ?_, fun j hj0 hj => ?_⟩
  · rw [go 13 (by decide) (by decide), h613, hpar, outF]
    split_ifs with hFF <;> simp [hFF]
  · rw [g16, h613, hd_flagW, fo 16 (by decide), e516, hpar, outC]
    split_ifs with hFF <;> simp [hFF]
  · rw [g17, h613, hd_flagW, fo 17 (by decide), e517, hpar, outT]
    split_ifs with hFF <;> simp [hFF]
  · have a : ∀ i : Fin 42, 13 ≤ i.val → i.val ≤ 28 → j ≠ i := by
      rintro i h1 h2 rfl; omega
    rw [go j (a 16 (by decide) (by decide)) (a 17 (by decide) (by decide)),
      fo j (a 13 (by decide) (by decide)),
      mo j (a 25 (by decide) (by decide)) (a 26 (by decide) (by decide))
        (a 27 (by decide) (by decide)) (a 28 (by decide) (by decide)),
      e4 j (a 24 (by decide) (by decide)),
      p2 j (a 15 (by decide) (by decide)) (a 16 (by decide) (by decide))
        (a 17 (by decide) (by decide)) (a 18 (by decide) (by decide))
        (a 20 (by decide) (by decide)) (a 21 (by decide) (by decide))
        (a 22 (by decide) (by decide)) (a 23 (by decide) (by decide)),
      e1 j (a 14 (by decide) (by decide)) hj0]

/-- **The setup of the parser**: skip the parameters word, read the key and split it, and parse
the rest of the input if it is at most `2N − 1` bits long. -/
def setupP (lA le N T0 : ℕ) (L : List ℕ) : Prog 42 :=
  NumberKit.dropN 0 (2 * lA + 1) ⨾ rdN 10 0 21 N ⨾ moveN 11 10 le ⨾ .prim (.copy 12 0) ⨾
    NumberKit.dropN 12 (2 * N - 1) ⨾ .ifBlank 12 (parseP N T0 L) (Prog.nop 12)

/-- **The output of the parser**: `frame (encodeTuple [pw, k_m, c, t]) ++ frame k_e ++ frame c ++
frame F`. -/
def postP (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 10 N ⨾ .prim (.copy 32 16) ⨾ frmN 30 16 N ⨾
    frmN 30 17 N ⨾ frmN 1 30 nn ⨾ frmN 1 11 N ⨾ frmN 1 32 N ⨾ frmN 1 13 N

theorem take_drop_helper (A B C : List Bool) (n : ℕ) (h : A.length + B.length ≤ n) :
    ((A ++ (B ++ C)).take n).drop A.length = B ++ C.take (n - A.length - B.length) := by
  rw [List.take_append, List.take_of_length_le (by omega), List.drop_left,
    List.take_append, List.take_of_length_le (by omega), Nat.sub_sub]

theorem outF_none : outF none = [] := rfl
theorem outC_none : outC none = [] := rfl
theorem outT_none : outT none = [] := rfl

theorem len_outCT {T0 : ℕ} {lens : Finset ℕ} {N : ℕ} (hN2 : 2 ≤ N)
    (hval : ∀ c t : List Bool, c.length ∈ lens → t.length ≤ T0 →
      2 * c.length + 2 * t.length + 2 < N) (w : List Bool) :
    2 * (outC (parseW T0 lens w)).length + 2 * (outT (parseW T0 lens w)).length + 2 ≤ N ∧
      (outF (parseW T0 lens w)).length ≤ 1 := by
  rcases parseW_eq T0 lens w with hn | ⟨c, t, hct⟩
  · rw [hn]; simp [outC, outT, outF, flagW]; omega
  · obtain ⟨_, hc, ht⟩ := parseW_some.mp hct
    have := hval c t hc ht
    rw [hct]; simp [outC, outT, outF, flagW]; omega

theorem run_setupP (pwa ke km w : List Bool) (N nn T0 : ℕ) (lens : Finset ℕ)
    (hN1 : 2 * pwa.length + 2 * (ke.length + km.length) + 2 + 2 * N ≤ nn)
    (hk : ke.length + km.length < N)
    (hval : ∀ c t : List Bool, c.length ∈ lens → t.length ≤ T0 →
      2 * c.length + 2 * t.length + 2 < N) :
    let r := run (setupP pwa.length ke.length N T0 (lens.sort (· ≤ ·)))
      (Function.update (inputStore 0 ((encodeTuple [pwa, ke ++ km, w]).take (nn + 1))) 2 [])
    r 10 = km ∧ r 11 = ke ∧ r 13 = outF (parseW T0 lens w) ∧ r 16 = outC (parseW T0 lens w) ∧
      r 17 = outT (parseW T0 lens w) ∧ r 1 = [] ∧ r 30 = [] ∧ r 32 = [] := by
  intro r
  set X := (encodeTuple [pwa, ke ++ km, w]).take (nn + 1) with hX
  set s0 := Function.update (inputStore (0 : Fin 42) X) 2 [] with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → s0 j = [] := by
    intro j h0; by_cases h2 : j = 2 <;> simp [hs0, inputStore, h0, h2]
  set M := nn + 1 - (2 * pwa.length + 1) - (2 * (ke ++ km).length + 1) with hM
  have hMge : 2 * N ≤ M := by simp only [hM, List.length_append]; omega
  set R := (MultiTapeTM.frame w).take M with hR
  have hX0 : X.drop (2 * pwa.length + 1) = MultiTapeTM.frame (ke ++ km) ++ R := by
    rw [hX, Prog.encodeTuple_cons, Prog.encodeTuple_cons, Prog.encodeTuple_single,
      ← Prog.length_frame pwa, take_drop_helper _ _ _ _ (by
        rw [Prog.length_frame, Prog.length_frame, List.length_append]; omega),
      Prog.length_frame, Prog.length_frame]
  simp only [r, setupP, run_seq]
  rw [NumberKit.run_dropN (0 : Fin 42) (2 * pwa.length + 1)]
  set s1 := Function.update s0 0 ((s0 0).drop (2 * pwa.length + 1)) with hs1
  have e10 : s1 0 = MultiTapeTM.frame (ke ++ km) ++ R := by
    rw [← hX0]; simp [hs1, hs0, inputStore]
  rw [run_rdN (o := 10) (x := 0) (d := 21) (by decide) (by decide) (by decide) (ke ++ km) R N s1
    e10 (by simp [hs1, hb0 21 (by decide)]) (by rw [List.length_append]; omega)]
  set s2 := Function.update (Function.update s1 10 (s1 10 ++ (ke ++ km))) 0 R with hs2
  rw [run_moveN (o := 11) (x := 10) (by decide)]
  set s3 := Function.update (Function.update s2 11 (s2 11 ++ (s2 10).take ke.length)) 10
    ((s2 10).drop ke.length) with hs3
  have e3_10 : s3 10 = km := by simp [hs3, hs2, hs1, hb0 10 (by decide)]
  have e3_11 : s3 11 = ke := by simp [hs3, hs2, hs1, hb0 10 (by decide), hb0 11 (by decide)]
  have e3_0 : s3 0 = R := by simp [hs3, hs2]
  have e3o : ∀ j : Fin 42, j ≠ 0 → j ≠ 10 → j ≠ 11 → s3 j = [] := by
    intro j a b c; simp [hs3, hs2, hs1, a, b, c, hb0 j a]
  rw [run_prim, NumberKit.run_dropN, run_ifBlank]
  set s4 := Function.update (Prim.apply (.copy 12 0) s3) 12
    ((Prim.apply (.copy 12 0) s3 12).drop (2 * N - 1)) with hs4
  have e4_12 : s4 12 = R.drop (2 * N - 1) := by simp [hs4, Prim.apply, e3_0]
  have e4 : ∀ j : Fin 42, j ≠ 12 → s4 j = s3 j := by intro j a; simp [hs4, Prim.apply, a]
  have hRw : ∀ c t, parseW T0 lens w = some (c, t) → R = MultiTapeTM.frame w ∧ w.length < N := by
    intro c t hct
    obtain ⟨hw, hc, ht⟩ := parseW_some.mp hct
    have hv := hval c t hc ht
    have hwl : w.length = 2 * c.length + 2 * t.length + 2 := by rw [hw, len_tuple2]
    refine ⟨List.take_of_length_le (by rw [Prog.length_frame]; omega), by omega⟩
  split_ifs with hg
  · -- the rest is short: it is the frame of `w`
    rw [e4_12, List.drop_eq_nil_iff] at hg
    have hRf : R = MultiTapeTM.frame w := by
      by_contra hne
      have : R.length = M := by
        rw [hR, List.length_take]
        by_contra h'
        apply hne
        exact List.take_of_length_le (by omega)
      omega
    have hwN : w.length < N := by
      have := congrArg List.length hRf; rw [Prog.length_frame] at this; omega
    obtain ⟨p13, p16, p17, po⟩ := run_parseP N T0 lens w s4
      (by rw [e4 0 (by decide), e3_0, hRf]) hwN
      (fun j h1 h2 => by
        by_cases h12 : j = 12
        · subst h12; exact absurd h1 (by decide)
        · rw [e4 j h12]; exact e3o j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
            (by rintro rfl; simp at h1))
    refine ⟨?_, ?_, p13, p16, p17, ?_, ?_, ?_⟩
    · rw [po 10 (by decide) (by decide), e4 10 (by decide), e3_10]
    · rw [po 11 (by decide) (by decide), e4 11 (by decide), e3_11]
    · rw [po 1 (by decide) (by decide), e4 1 (by decide)]; exact e3o 1 (by decide) (by decide) (by decide)
    · rw [po 30 (by decide) (by decide), e4 30 (by decide)]; exact e3o 30 (by decide) (by decide) (by decide)
    · rw [po 32 (by decide) (by decide), e4 32 (by decide)]; exact e3o 32 (by decide) (by decide) (by decide)
  · -- the rest is long: no pair
    have hnone : parseW T0 lens w = none := by
      rcases parseW_eq T0 lens w with hn | ⟨c, t, hct⟩
      · exact hn
      · exfalso
        obtain ⟨hRf, hwN⟩ := hRw c t hct
        apply hg
        rw [e4_12, hRf, List.drop_eq_nil_iff, Prog.length_frame]; omega
    rw [run_nop, hnone, outF_none, outC_none, outT_none]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e4 10 (by decide), e3_10]
    · rw [e4 11 (by decide), e3_11]
    all_goals (rw [e4 _ (by decide)]; exact e3o _ (by decide) (by decide) (by decide))

theorem out_postP (pw km ke c t f : List Bool) (N nn : ℕ) (s : Store 42) (h10 : s 10 = km)
    (h11 : s 11 = ke) (h13 : s 13 = f) (h16 : s 16 = c) (h17 : s 17 = t) (h1 : s 1 = [])
    (h30 : s 30 = []) (h32 : s 32 = []) (hkm : km.length ≤ N) (hke : ke.length ≤ N)
    (hc : c.length ≤ N) (ht : t.length ≤ N) (hf : f.length ≤ N)
    (hC : (encodeTuple [pw, km, c, t]).length ≤ nn) :
    run (postP pw N nn) s 1 =
      MultiTapeTM.frame (encodeTuple [pw, km, c, t]) ++ encodeTuple [ke, c, f] := by
  simp only [postP, run_seq]
  rw [run_emitW]
  set s1 := Function.update s 30 (s 30 ++ MultiTapeTM.frame pw) with hs1
  rw [run_frmN (o := 30) (a := 10) (by decide) N s1 (by simp [hs1, h10]; exact hkm)]
  set s2 := Function.update (Function.update s1 30 (s1 30 ++ MultiTapeTM.frame (s1 10))) 10 []
    with hs2
  rw [run_prim]
  set s3 := Prim.apply (.copy 32 16) s2 with hs3
  rw [run_frmN (o := 30) (a := 16) (by decide) N s3 (by simp [hs3, Prim.apply, hs2, hs1, h16]; exact hc)]
  set s4 := Function.update (Function.update s3 30 (s3 30 ++ MultiTapeTM.frame (s3 16))) 16 []
    with hs4
  rw [run_frmN (o := 30) (a := 17) (by decide) N s4
    (by simp [hs4, hs3, Prim.apply, hs2, hs1, h17]; exact ht)]
  set s5 := Function.update (Function.update s4 30 (s4 30 ++ MultiTapeTM.frame (s4 17))) 17 []
    with hs5
  have e530 : s5 30 = encodeTuple [pw, km, c, t] := by
    simp [hs5, hs4, hs3, Prim.apply, hs2, hs1, h30, h10, h16, h17, Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s5 (by rw [e530]; exact hC)]
  set s6 := Function.update (Function.update s5 1 (s5 1 ++ MultiTapeTM.frame (s5 30))) 30 []
    with hs6
  rw [run_frmN (o := 1) (a := 11) (by decide) N s6
    (by simp [hs6, hs5, hs4, hs3, Prim.apply, hs2, hs1, h11]; exact hke)]
  set s7 := Function.update (Function.update s6 1 (s6 1 ++ MultiTapeTM.frame (s6 11))) 11 []
    with hs7
  rw [run_frmN (o := 1) (a := 32) (by decide) N s7
    (by simp [hs7, hs6, hs5, hs4, hs3, Prim.apply, hs2, hs1, h16]; exact hc)]
  set s8 := Function.update (Function.update s7 1 (s7 1 ++ MultiTapeTM.frame (s7 32))) 32 []
    with hs8
  rw [run_frmN (o := 1) (a := 13) (by decide) N s8
    (by simp [hs8, hs7, hs6, hs5, hs4, hs3, Prim.apply, hs2, hs1, h13]; exact hf)]
  have e81 : s8 1 = MultiTapeTM.frame (encodeTuple [pw, km, c, t]) ++ MultiTapeTM.frame ke ++
      MultiTapeTM.frame c := by
    rw [← e530]
    simp [hs8, hs7, hs6, hs5, hs4, hs3, Prim.apply, hs2, hs1, h1, h11, h16]
  have e813 : s8 13 = f := by simp [hs8, hs7, hs6, hs5, hs4, hs3, Prim.apply, hs2, hs1, h13]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 13 by decide), Function.update_self]
  rw [e81, e813]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-! ### The glue `G` of `D` -/

/-- Read `w_V` (decoded onto `22`), `k_e` (onto `28`), `c` (onto `31`), the flag (onto `32`). -/
def setupG (N : ℕ) : Prog 42 := setupZ N ⨾ rdN 28 0 27 N ⨾ rdN 31 0 27 N ⨾ rdN 32 0 27 N

/-- The verdict bit onto `35`: `F ∧ dec1 w_V = [1]`. -/
def accP : Prog 42 :=
  emitW 33 [true] ⨾ .prim (.eq 22 33 34) ⨾
    .ifBit 32 (.ifBit 34 (.prim (.snoc 35 true)) (.prim (.snoc 35 false))) (.prim (.snoc 35 false))

/-- Output `frame (encodeTuple [pw, k_e, c]) ++ frame [acc]`. -/
def postG (pw : List Bool) (N nn : ℕ) : Prog 42 :=
  accP ⨾ emitW 30 (MultiTapeTM.frame pw) ⨾ frmN 30 28 N ⨾ frmN 30 31 N ⨾ frmN 1 30 nn ⨾
    frmN 1 35 N

theorem run_accP (s : Store 42) (h33 : s 33 = []) (h35 : s 35 = []) :
    run accP s 35 = [hd (s 32) && decide (s 22 = [true])] ∧
      ∀ j : Fin 42, j ≠ 33 → j ≠ 34 → j ≠ 35 → run accP s j = s j := by
  simp only [accP, run_seq, run_emitW, run_prim, run_ifBit]
  constructor
  · split_ifs with h1 h2 <;> simp_all [Prim.apply, Function.update_apply]
  · intro j a b c
    split_ifs <;> simp_all [Prim.apply, Function.update_apply]

/-- **The glue between `V` and `D_s`**: on `frame w_V ++ encodeTuple [k_e, c, f]`, output
`frame (encodeTuple [pw, k_e, c]) ++ frame [hd f ∧ dec1 w_V = [1]]`. -/
theorem out_G (pw wv ke c f u : List Bool) (N nn : ℕ) (hw : wv.length < N) (hke : ke.length < N)
    (hc : c.length < N) (hf : f.length < N) (hC : (encodeTuple [pw, ke, c]).length ≤ nn) :
    run (postG pw N nn) (run coreT (run (setupG N) (Function.update (inputStore 0
      (MultiTapeTM.frame wv ++ encodeTuple [ke, c, f])) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pw, ke, c]) ++
        MultiTapeTM.frame [hd f && decide (StreamCipher.dec1 wv = [true])] := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame wv ++ encodeTuple [ke, c, f])) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wv (encodeTuple [ke, c, f]) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have hz : ∀ j : Fin 42, 27 ≤ j.val → s1 j = [] := fun j hj => by
    rw [zo j (by rintro rfl; simp at hj) (Or.inr (by omega))]
    exact hb0 j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
  have e1 : s1 1 = [] := by
    rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  have z0' : s1 0 = MultiTapeTM.frame ke ++ (MultiTapeTM.frame c ++ MultiTapeTM.frame f) := by
    rw [z0]; simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  simp only [setupG, run_seq, ← hs1, coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) ke (MultiTapeTM.frame c ++ MultiTapeTM.frame f) N s1 z0'
    (hz 27 (by decide)) hke]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ ke)) 0
    (MultiTapeTM.frame c ++ MultiTapeTM.frame f) with hs2
  rw [run_rdN (o := 31) (x := 0) (d := 27) (by decide) (by decide) (by decide) c (MultiTapeTM.frame f) N s2
    (by simp [hs2]) (by simp [hs2, hz 27 (by decide)]) hc]
  set s3 := Function.update (Function.update s2 31 (s2 31 ++ c)) 0 (MultiTapeTM.frame f) with hs3
  rw [run_rdN (o := 32) (x := 0) (d := 27) (by decide) (by decide) (by decide) f [] N s3
    (by simp [hs3]) (by simp [hs3, hs2, hz 27 (by decide)]) hf]
  set s4 := Function.update (Function.update s3 32 (s3 32 ++ f)) 0 [] with hs4
  have e4_22 : s4 22 = StreamCipher.dec1 wv := by simp [hs4, hs3, hs2, z22]
  have e4_28 : s4 28 = ke := by simp [hs4, hs3, hs2, hz 28 (by decide)]
  have e4_31 : s4 31 = c := by simp [hs4, hs3, hs2, hz 31 (by decide)]
  have e4_32 : s4 32 = f := by simp [hs4, hs3, hs2, hz 32 (by decide)]
  have e4_z : ∀ j : Fin 42, j ≠ 28 → j ≠ 31 → j ≠ 32 → 27 ≤ j.val → s4 j = [] := by
    intro j a b c' hj
    have h0 : j ≠ 0 := by rintro rfl; simp at hj
    simp [hs4, hs3, hs2, a, b, c', h0, hz j hj]
  have e4_1 : s4 1 = [] := by simp [hs4, hs3, hs2, e1]
  obtain ⟨a35, ao⟩ := run_accP s4 (e4_z 33 (by decide) (by decide) (by decide) (by decide))
    (e4_z 35 (by decide) (by decide) (by decide) (by decide))
  rw [e4_32, e4_22] at a35
  simp only [postG, run_seq]
  set s5 := run accP s4 with hs5
  rw [run_emitW]
  set s6 := Function.update s5 30 (s5 30 ++ MultiTapeTM.frame pw) with hs6
  rw [run_frmN (o := 30) (a := 28) (by decide) N s6
    (by simp [hs6, ao 28 (by decide) (by decide) (by decide), e4_28]; omega)]
  set s7 := Function.update (Function.update s6 30 (s6 30 ++ MultiTapeTM.frame (s6 28))) 28 []
    with hs7
  rw [run_frmN (o := 30) (a := 31) (by decide) N s7
    (by simp [hs7, hs6, ao 31 (by decide) (by decide) (by decide), e4_31]; omega)]
  set s8 := Function.update (Function.update s7 30 (s7 30 ++ MultiTapeTM.frame (s7 31))) 31 []
    with hs8
  have e830 : s8 30 = encodeTuple [pw, ke, c] := by
    simp [hs8, hs7, hs6, ao 28 (by decide) (by decide) (by decide),
      ao 31 (by decide) (by decide) (by decide), ao 30 (by decide) (by decide) (by decide), e4_28,
      e4_31, e4_z 30 (by decide) (by decide) (by decide) (by decide), Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]
  rw [run_frmN (o := 1) (a := 30) (by decide) nn s8 (by rw [e830]; exact hC)]
  set s9 := Function.update (Function.update s8 1 (s8 1 ++ MultiTapeTM.frame (s8 30))) 30 []
    with hs9
  have e935 : s9 35 = [hd f && decide (StreamCipher.dec1 wv = [true])] := by
    simp [hs9, hs8, hs7, hs6, ← hs5, a35]
  rw [run_frmN (o := 1) (a := 35) (by decide) N s9 (by rw [e935]; simp; omega)]
  have e91 : s9 1 = MultiTapeTM.frame (encodeTuple [pw, ke, c]) := by
    rw [← e830]; simp [hs9, hs8, hs7, hs6, ao 1 (by decide) (by decide) (by decide), e4_1]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 35 by decide), Function.update_self]
  rw [e91, e935]

/-! ### The output glue `Y` of `D` -/

/-- Output `encodeTuple [[acc], m]`, `m = dec1 w_D` if `acc`, the empty word otherwise. -/
def postY (N : ℕ) : Prog 42 :=
  rdN 28 0 27 N ⨾ .ifBit 28 (Prog.nop 22) (.prim (.clear 22)) ⨾ frmN 1 28 N ⨾ frmN 1 22 N

theorem out_Y (wd u : List Bool) (acc : Bool) (N : ℕ) (hw : wd.length < N) (hN : 2 ≤ N) :
    run (postY N) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame wd ++ MultiTapeTM.frame [acc])) 2 u))) 1 =
      encodeTuple [[acc], if acc then StreamCipher.dec1 wd else []] := by
  set s0 := Function.update (inputStore (0 : Fin 42)
    (MultiTapeTM.frame wd ++ MultiTapeTM.frame [acc])) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wd (MultiTapeTM.frame [acc]) s0
    (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  have hz : ∀ j : Fin 42, 27 ≤ j.val → s1 j = [] := fun j hj => by
    rw [zo j (by rintro rfl; simp at hj) (Or.inr (by omega))]
    exact hb0 j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
  have e1 : s1 1 = [] := by
    rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  have hdl := (length_dec1_le wd).trans hw.le
  simp only [postY, run_seq, coreT, run_nop]
  rw [run_rdN (o := 28) (x := 0) (d := 27) (by decide) (by decide) (by decide) [acc] [] N s1
    (by rw [z0, List.append_nil]) (hz 27 (by decide)) (by simp; omega)]
  set s2 := Function.update (Function.update s1 28 (s1 28 ++ [acc])) 0 [] with hs2
  have e228 : s2 28 = [acc] := by simp [hs2, hz 28 (by decide)]
  rw [run_ifBit, e228]
  cases acc
  · simp only [hd, Bool.false_eq_true, if_false, run_prim]
    rw [run_frmN (o := 1) (a := 28) (by decide) N _ (by simp [Prim.apply, e228]; omega)]
    rw [run_frmN (o := 1) (a := 22) (by decide) N _ (by simp [Prim.apply])]
    simp [Prim.apply, hs2, e1, hz 28 (by decide), Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  · simp only [hd, ite_true, run_nop]
    rw [run_frmN (o := 1) (a := 28) (by decide) N _ (by simp [e228]; omega)]
    rw [run_frmN (o := 1) (a := 22) (by decide) N _ (by simp [hs2, z22]; exact hdl)]
    simp [hs2, e1, z22, hz 28 (by decide), Prog.encodeTuple_cons, Prog.encodeTuple_nil]


/-! ### Structure of the programs of `D` -/

theorem cf_ifBit {j : Fin 42} {p q : Prog 42} (hp : p.CoinFree) (hq : q.CoinFree) :
    (Prog.ifBit j p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *; exact ⟨hp, hq⟩

theorem cf_ifBlank {j : Fin 42} {p q : Prog 42} (hp : p.CoinFree) (hq : q.CoinFree) :
    (Prog.ifBlank j p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at *; exact ⟨hp, hq⟩

theorem cf_nop (j : Fin 42) : (Prog.nop j).CoinFree := rfl

theorem lf_dropN' (x : Fin 42) : ∀ n, (NumberKit.dropN x n).LoopFree
  | 0 => trivial
  | n + 1 => ⟨trivial, lf_dropN' x n⟩

theorem cf_dropN' (x : Fin 42) : ∀ n, (NumberKit.dropN x n).CoinFree
  | 0 => rfl
  | n + 1 => cf_seq (cf_prim _) (cf_dropN' x n)

theorem pcount_dropN' (x : Fin 42) : ∀ n, pcount (NumberKit.dropN x n) = n + 1
  | 0 => rfl
  | n + 1 => by simp only [NumberKit.dropN, pcount, pcount_dropN' x n]; omega

theorem lf_pairP' (N : ℕ) : (pairP N).LoopFree := lf_pairP N

theorem cf_pairP (N : ℕ) : (pairP N).CoinFree :=
  cf_seq (cf_prim _) (cf_seq (cf_rdLoop _ _ _ _) (cf_seq (cf_prim _) (cf_seq (cf_rdLoop _ _ _ _)
    (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_frmN _ _ _)
      (cf_seq (cf_frmN _ _ _) (cf_prim _)))))))))

theorem pcount_pairP (N : ℕ) : pcount (pairP N) = 26 * N + 12 := by
  simp only [pairP, pcount, pcount_rdLoop, pcount_frmN]; ring

theorem lf_msgBlk (l : ℕ) : (msgBlk l).LoopFree :=
  ⟨trivial, trivial, lf_dropN' _ _, lf_emitW' _ _, trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

theorem cf_msgBlk (l : ℕ) : (msgBlk l).CoinFree :=
  cf_seq (cf_prim _) (cf_seq (cf_prim _) (cf_seq (cf_dropN' _ _) (cf_seq (cf_emitW _ _)
    (cf_seq (cf_prim _) (cf_seq (cf_ifBit (cf_seq (cf_prim _) (cf_prim _)) (cf_nop _))
      (cf_prim _))))))

theorem pcount_msgBlk (l : ℕ) : pcount (msgBlk l) = l + 11 := by
  simp only [msgBlk, pcount, pcount_dropN', DHM.pcount_emitW, Prog.nop, List.length_singleton]
  ring

theorem lf_msgChk : ∀ L : List ℕ, (msgChk L).LoopFree
  | [] => trivial
  | l :: L => ⟨lf_msgBlk l, lf_msgChk L⟩

theorem cf_msgChk : ∀ L : List ℕ, (msgChk L).CoinFree
  | [] => rfl
  | l :: L => cf_seq (cf_msgBlk l) (cf_msgChk L)

theorem pcount_msgChk : ∀ L : List ℕ, pcount (msgChk L) = (L.map (· + 11)).sum + 1
  | [] => rfl
  | l :: L => by
    simp only [msgChk, pcount, pcount_msgBlk, pcount_msgChk L, List.map_cons, List.sum_cons]
    ring

theorem lf_flagP : flagP.LoopFree := ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
theorem cf_flagP : flagP.CoinFree :=
  cf_ifBit (cf_ifBit (cf_ifBlank (cf_prim _) (cf_nop _)) (cf_nop _)) (cf_nop _)
theorem lf_cleanP : cleanP.LoopFree := ⟨trivial, trivial, trivial⟩
theorem cf_cleanP : cleanP.CoinFree := cf_ifBit (cf_nop _) (cf_seq (cf_prim _) (cf_prim _))

theorem lf_parseP (N T0 : ℕ) (L : List ℕ) : (parseP N T0 L).LoopFree :=
  ⟨lf_rdN _ _ _ _, lf_pairP N, trivial, lf_dropN' _ _, lf_msgChk L, lf_flagP, lf_cleanP⟩

theorem cf_parseP (N T0 : ℕ) (L : List ℕ) : (parseP N T0 L).CoinFree :=
  cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_pairP N) (cf_seq (cf_prim _) (cf_seq (cf_dropN' _ _)
    (cf_seq (cf_msgChk L) (cf_seq cf_flagP cf_cleanP)))))

theorem lf_setupP (lA le N T0 : ℕ) (L : List ℕ) : (setupP lA le N T0 L).LoopFree :=
  ⟨lf_dropN' _ _, lf_rdN _ _ _ _, lf_moveN _ _ _, trivial, lf_dropN' _ _,
    ⟨lf_parseP N T0 L, trivial⟩⟩

theorem cf_setupP (lA le N T0 : ℕ) (L : List ℕ) : (setupP lA le N T0 L).CoinFree :=
  cf_seq (cf_dropN' _ _) (cf_seq (cf_rdN _ _ _ _) (cf_seq (NumberKit.coinFree_moveN _ _ _)
    (cf_seq (cf_prim _) (cf_seq (cf_dropN' _ _) (cf_ifBlank (cf_parseP N T0 L) (cf_nop _))))))

theorem pcount_setupP (lA le N T0 : ℕ) (L : List ℕ) :
    pcount (setupP lA le N T0 L) =
      (2 * lA + 2) + (8 * N + 2) + (2 * le + 1) + 1 + (2 * N - 1 + 1) +
        ((8 * N + 2) + (26 * N + 12) + 1 + (T0 + 1) + ((L.map (· + 11)).sum + 1) + 7 + 4 + 1 + 1)
          := by
  simp only [setupP, parseP, pcount, pcount_dropN', pcount_rdN, pcount_moveN, pcount_pairP,
    pcount_msgChk, flagP, cleanP, Prog.nop]
  ring

theorem lf_postP (pw : List Bool) (N nn : ℕ) : (postP pw N nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_frmN _ _ _, trivial, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _,
    lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩

theorem cf_postP (pw : List Bool) (N nn : ℕ) : (postP pw N nn).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_prim _) (cf_seq (cf_frmN _ _ _)
    (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
      (cf_frmN _ _ _))))))))

theorem pcount_postP (pw : List Bool) (N nn : ℕ) :
    pcount (postP pw N nn) = (2 * pw.length + 2) + 6 * (5 * N + 2) + 1 + (5 * nn + 2) := by
  simp only [postP, pcount, DHM.pcount_emitW, pcount_frmN, Prog.length_frame]; ring

theorem lf_setupG (N : ℕ) : (setupG N).LoopFree :=
  ⟨lf_setupZ N, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _⟩

theorem cf_setupG (N : ℕ) : (setupG N).CoinFree :=
  cf_seq (cf_setupZ N) (cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_rdN _ _ _ _) (cf_rdN _ _ _ _)))

theorem lf_postG (pw : List Bool) (N nn : ℕ) : (postG pw N nn).LoopFree :=
  ⟨⟨lf_emitW' _ _, trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, lf_emitW' _ _, lf_frmN _ _ _,
    lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩

theorem cf_postG (pw : List Bool) (N nn : ℕ) : (postG pw N nn).CoinFree :=
  cf_seq (cf_seq (cf_emitW _ _) (cf_seq (cf_prim _) (cf_ifBit (cf_ifBit (cf_prim _) (cf_prim _))
    (cf_prim _)))) (cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
      (cf_seq (cf_frmN _ _ _) (cf_frmN _ _ _)))))

theorem pcount_postG (pw : List Bool) (N nn : ℕ) :
    pcount (postG pw N nn) = 8 + (2 * pw.length + 2) + 3 * (5 * N + 2) + (5 * nn + 2) := by
  simp only [postG, accP, pcount, DHM.pcount_emitW, pcount_frmN, Prog.length_frame,
    List.length_singleton]; ring

theorem lf_postY (N : ℕ) : (postY N).LoopFree :=
  ⟨lf_rdN _ _ _ _, ⟨trivial, trivial⟩, lf_frmN _ _ _, lf_frmN _ _ _⟩

theorem cf_postY (N : ℕ) : (postY N).CoinFree :=
  cf_seq (cf_rdN _ _ _ _) (cf_seq (cf_ifBit (cf_nop _) (cf_prim _)) (cf_seq (cf_frmN _ _ _)
    (cf_frmN _ _ _)))

theorem pcount_postY (N : ℕ) : pcount (postY N) = (8 * N + 2) + 3 + 2 * (5 * N + 2) := by
  simp only [postY, pcount, pcount_rdN, pcount_frmN, Prog.nop]; ring

theorem shapeP (lA le N T0 : ℕ) (L : List ℕ) (pw : List Bool) (nn : ℕ) :
    Shape 0 (setupP lA le N T0 L) coreT (postP pw N nn)
      (3 * 0 + 1 + pcount (setupP lA le N T0 L)) (pcount (postP pw N nn)) :=
  shapeT (lf_setupP lA le N T0 L) (cf_setupP lA le N T0 L) (lf_postP pw N nn) (cf_postP pw N nn)

theorem shapeG (pw : List Bool) (N nn : ℕ) : Shape 0 (setupG N) coreT (postG pw N nn)
    (3 * 0 + 1 + pcount (setupG N)) (pcount (postG pw N nn)) :=
  shapeT (lf_setupG N) (cf_setupG N) (lf_postG pw N nn) (cf_postG pw N nn)

theorem shapeY (N : ℕ) : Shape 0 (setupZ N) coreT (postY N)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postY N)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postY N) (cf_postY N)


/-! ### The machine of `D` -/

section DecMachine

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- `P`: the parser. -/
noncomputable def machP : Machine :=
  machB 0 (setupP (pwA secBits pE pM).length pE.keyLen (Nb secBits pE pM e mac) (EtM.tagCap mac)
      (pM.msgLens.sort (· ≤ ·)))
    coreT (postP (pwM pM) (Nb secBits pE pM e mac) (nn secBits pE pM e mac)) (nn secBits pE pM e mac)

/-- `G`: the glue between `V` and `D_s`. -/
noncomputable def machG : Machine :=
  machB 0 (setupG (Nb secBits pE pM e mac)) coreT
    (postG (pwE pE) (Nb secBits pE pM e mac) (nn secBits pE pM e mac)) (nn secBits pE pM e mac)

/-- `Y`: the output glue of `D`. -/
noncomputable def machY : Machine :=
  machB 0 (setupZ (Nb secBits pE pM e mac)) coreT (postY (Nb secBits pE pM e mac))
    (nn secBits pE pM e mac)

/-- **`D_EtM`**: `P`, `V` with `(k_e, c, F)` carried along, `G`, `D_s` with the verdict carried
along, `Y`. -/
noncomputable def decM : Machine :=
  (machP secBits pE pM e mac).andThenLin
    ((Carry.onFirst (mac.machine MAC.Alg.verify) (nn secBits pE pM e mac)).andThenLin
      ((machG secBits pE pM e mac).andThenLin
        ((Carry.onFirst (e.machine Cipher.Alg.dec) (nn secBits pE pM e mac)).andThenLin
          (machY secBits pE pM e mac))))

theorem deterministic_decM : (decM secBits pE pM e mac).Deterministic := by
  have hP := deterministic_machB (shapeP (pwA secBits pE pM).length pE.keyLen
    (Nb secBits pE pM e mac) (EtM.tagCap mac) (pM.msgLens.sort (· ≤ ·)) (pwM pM)
    (nn secBits pE pM e mac)) (nn secBits pE pM e mac)
  have hG := deterministic_machB (shapeG (pwE pE) (Nb secBits pE pM e mac)
    (nn secBits pE pM e mac)) (nn secBits pE pM e mac)
  have hY := deterministic_machB (shapeY (Nb secBits pE pM e mac)) (nn secBits pE pM e mac)
  exact Carry.deterministic_andThenLin _ _ hP (Carry.deterministic_andThenLin _ _
    (Carry.deterministic_onFirst _ (mac.deterministic MAC.Alg.verify rfl) _)
    (Carry.deterministic_andThenLin _ _ hG (Carry.deterministic_andThenLin _ _
      (Carry.deterministic_onFirst _ (e.deterministic Cipher.Alg.dec rfl) _) hY)))

/-- **The encrypt-then-MAC implementation** built from `e` and `mac`. -/
noncomputable def impl : Impl AE.sig where
  machine a := if a = AE.Alg.enc then encM secBits pE pM e mac else decM secBits pE pM e mac
  deterministic a ha := by
    by_cases h0 : a = AE.Alg.enc
    · subst h0; exact absurd ha (by decide)
    · simp only [h0, if_false]
      exact deterministic_decM secBits pE pM e mac

theorem machine_enc : (impl secBits pE pM e mac).machine AE.Alg.enc = encM secBits pE pM e mac := by
  simp [impl]

theorem machine_dec : (impl secBits pE pM e mac).machine AE.Alg.dec = decM secBits pE pM e mac := by
  simp [impl, AE.Alg.enc, AE.Alg.dec]

variable {secBits pE pM e mac}

theorem len_outC_le (T0 : ℕ) (lens : Finset ℕ) (w : List Bool) :
    (outC (parseW T0 lens w)).length ≤ (encFinset lens).length ∧
      (outT (parseW T0 lens w)).length ≤ T0 := by
  rcases parseW_eq T0 lens w with hn | ⟨c, t, hct⟩
  · rw [hn]; simp [outC, outT]
  · obtain ⟨_, hc, ht⟩ := parseW_some.mp hct
    rw [hct]; simp only [outC, outT, Option.getD_some]
    exact ⟨le_length_encFinset hc, ht⟩

/-- The verdict of `D_EtM` for the parse `r` and the output `w_V` of `V`. -/
noncomputable def accB (r : Option (List Bool × List Bool)) (wv : List Bool) : Bool :=
  r.isSome && decide (StreamCipher.dec1 wv = [true])

/-- **The output law of `D_EtM`** on `encodeTuple [pwA, k_e ++ k_m, w]`. -/
theorem run_decM (ke km w : List Bool) (hke : ke.length = pE.keyLen)
    (hkm : km.length = pM.keyLen) :
    (decM secBits pE pM e mac).run (encodeTuple [pwA secBits pE pM, ke ++ km, w]) =
      ((mac.machine MAC.Alg.verify).run (encodeTuple [pwM pM, km,
          outC (parseW (EtM.tagCap mac) pM.msgLens w),
          outT (parseW (EtM.tagCap mac) pM.msgLens w)])).bind fun wv =>
        ((e.machine Cipher.Alg.dec).run (encodeTuple [pwE pE, ke,
            outC (parseW (EtM.tagCap mac) pM.msgLens w)])).map fun wd =>
          encodeTuple [[accB (parseW (EtM.tagCap mac) pM.msgLens w) wv],
            if accB (parseW (EtM.tagCap mac) pM.msgLens w) wv then StreamCipher.dec1 wd else []] := by
  set N := Nb secBits pE pM e mac with hN
  set n := nn secBits pE pM e mac with hn
  set r := parseW (EtM.tagCap mac) pM.msgLens w with hr
  have hn8 : n = 8 * N := rfl
  have hNdef : N = 2 * ((pwA secBits pE pM).length + (pwE pE).length + (pwM pM).length +
      pE.keyLen + pM.keyLen + (encFinset pE.msgLens).length + (encFinset pM.msgLens).length +
      (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time +
      (mac.machine MAC.Alg.sign).time + (mac.machine MAC.Alg.verify).time) + 10 := rfl
  have hT0 : EtM.tagCap mac = (mac.machine MAC.Alg.sign).time := rfl
  have hval : ∀ c t : List Bool, c.length ∈ pM.msgLens → t.length ≤ EtM.tagCap mac →
      2 * c.length + 2 * t.length + 2 < N := by
    intro c t hc ht
    have := le_length_encFinset hc
    omega
  obtain ⟨hCT, hF⟩ := len_outCT (by omega) hval w
  obtain ⟨hC1, hT1⟩ := len_outC_le (EtM.tagCap mac) pM.msgLens w
  rw [← hr] at hCT hF hC1 hT1
  obtain ⟨p10, p11, p13, p16, p17, p1, p30, p32⟩ := run_setupP (pwA secBits pE pM) ke km w N n
    (EtM.tagCap mac) pM.msgLens (by omega) (by omega) hval
  rw [hke] at p10 p11 p13 p16 p17 p1 p30 p32
  rw [← hr] at p13 p16 p17
  rw [decM, Machine.run_andThenLin, machP, run_machB (shapeP _ _ _ _ _ _ _) n,
    BitString.uniformList_zero, PMF.pure_map, PMF.pure_bind, coreT, run_nop,
    out_postP (pwM pM) km ke (outC r) (outT r) (outF r) N n _ p10 p11 p13 p16 p17 p1 p30 p32
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [Glue.length_encodeTuple]; simp; omega)]
  set Vin := encodeTuple [pwM pM, km, outC r, outT r] with hVin
  have hVl : Vin.length ≤ N := by
    rw [hVin, Glue.length_encodeTuple]; simp; omega
  rw [Machine.run_andThenLin, Carry.run_onFirst _ n Vin _ (by
      rw [List.length_append, Prog.length_frame, len_tuple3]; omega),
    PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wv hwv
  have hwl := length_le_time_of_mem _ _ _ hwv
  simp only [Function.comp_apply]
  set Din := encodeTuple [pwE pE, ke, outC r] with hDin
  have hDl : Din.length ≤ N := by rw [hDin, len_tuple3]; omega
  have hfl : (outF r).length < N := by omega
  rw [Machine.run_andThenLin, machG, run_machB_zero (shapeG _ _ _) n _ (by
      rw [List.length_append, Prog.length_frame, Glue.length_encodeTuple]; simp; omega),
    out_G (pwE pE) wv ke (outC r) (outF r) [] N n (by omega) (by omega) (by omega) hfl
      (le_trans hDl (by omega)), PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n Din _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame]; simp; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro wd hwd
  have hdl := length_le_time_of_mem _ _ _ hwd
  simp only [Function.comp_apply]
  have hacc : (hd (outF r) && decide (StreamCipher.dec1 wv = [true])) = accB r wv := by
    simp [accB, outF]
  rw [hacc, machY, run_machB_zero (shapeY _) n _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame]; simp; omega),
    out_Y wd [] (accB r wv) N (by omega) (by omega)]

end DecMachine


/-! ### The laws -/

section LawsSec

variable {secBits : ℕ} {pE : Cipher.Params} {pM : MAC.Params} {e : Impl Cipher.sig}
  {mac : Impl MAC.sig}

/-- **`E` has the law of `E_EtM`.** -/
theorem law_enc (ke km m : List Bool) (hke : ke.length = pE.keyLen) (hkm : km.length = pM.keyLen)
    (hm : Cipher.IsMsg pE m) :
    AE.enc (EtM.params secBits pE pM) (impl secBits pE pM e mac) (ke ++ km) m =
      EtM.encLaw pE pM e mac ke km m := by
  rw [AE.enc, Glue.out1_eq_map _ _ rfl, machine_enc,
    show Cipher.paramsWord (EtM.params secBits pE pM) = pwA secBits pE pM from rfl,
    run_encM e mac ke km m hke hkm hm, PMF.map_bind, EtM.encLaw, Cipher.enc,
    Glue.out1_eq_map _ _ rfl, PMF.bind_map]
  congr 1
  funext we
  rw [Function.comp_apply, MAC.sign, Glue.out1_eq_map _ _ rfl, PMF.map_comp, PMF.map_comp]
  congr 1
  funext wt
  simp [PRFMAC.dec1_encodeTuple_single, pwE, pwM]

theorem map_fun_const {α β : Type} (μ : PMF α) (b : β) : μ.map (fun _ => b) = PMF.pure b :=
  PMF.map_const μ b

/-- `D_EtM` as a law on the parse. -/
theorem decLaw_eq (ke km w : List Bool) :
    EtM.decLaw pE pM e mac ke km w =
      match parseW (EtM.tagCap mac) pM.msgLens w with
      | some (c, t) => (MAC.accepts pM mac km c t).bind fun acc =>
          if acc then (Cipher.dec pE e ke c).map fun m => ([true], m) else PMF.pure ([false], [])
      | none => PMF.pure ([false], []) := by
  unfold EtM.decLaw parseW
  rcases hw : decodeArgs 2 w with _ | ⟨_ | ⟨c, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try rfl
  dsimp only
  have hiff : (c.length ∈ pM.msgLens ∧ t.length ≤ EtM.tagCap mac) ↔
      (MAC.IsMsg pM c ∧ t.length ≤ EtM.tagCap mac) := Iff.rfl
  by_cases h : MAC.IsMsg pM c ∧ t.length ≤ EtM.tagCap mac
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

/-- **`D` has the law of `D_EtM`.** -/
theorem law_dec (ke km w : List Bool) (hke : ke.length = pE.keyLen)
    (hkm : km.length = pM.keyLen) :
    AE.dec (EtM.params secBits pE pM) (impl secBits pE pM e mac) (ke ++ km) w =
      EtM.decLaw pE pM e mac ke km w := by
  have hdec : ∀ a b : List Bool,
      decodeTuple (AE.sig AE.Alg.dec).outputs.length (encodeTuple [a, b]) = [a, b] :=
    fun a b => decodeTuple_encodeTuple [a, b]
  rw [AE.dec, out2, Impl.run, PMF.map_comp, machine_dec,
    show Cipher.paramsWord (EtM.params secBits pE pM) = pwA secBits pE pM from rfl,
    run_decM ke km w hke hkm, PMF.map_bind, decLaw_eq]
  simp only [PMF.map_comp, Function.comp_def, hdec, List.getD_cons_zero, List.getD_cons_succ]
  rcases parseW_eq (EtM.tagCap mac) pM.msgLens w with hn | ⟨c, t, hct⟩
  · rw [hn]
    have : ∀ wv, accB (none : Option (List Bool × List Bool)) wv = false := fun wv => rfl
    simp only [this, Bool.false_eq_true, ite_false, map_fun_const]
    exact PMF.bind_const _ _
  · rw [hct]
    dsimp only
    rw [MAC.accepts, MAC.verify, Glue.out1_eq_map _ _ rfl, PMF.map_comp, PMF.bind_map]
    simp only [outC, outT, Option.getD_some]
    congr 1
    funext wv
    have hacc : accB (some (c, t)) wv = MAC.Accepts (StreamCipher.dec1 wv) := by
      simp [accB, MAC.Accepts]
    simp only [Function.comp_apply, hacc]
    by_cases hA : MAC.Accepts (StreamCipher.dec1 wv) = true
    · rw [Cipher.dec, Glue.out1_eq_map e Cipher.Alg.dec (rfl : (Cipher.sig Cipher.Alg.dec).outputs.length = 1)]
      simp only [hA, ite_true, PMF.map_comp, Function.comp_def]
      rfl
    · simp only [hA, Bool.false_eq_true, ite_false, map_fun_const]

/-- **The implementation has the laws of `E_EtM`.** -/
theorem isEtMImpl : EtM.IsEtMImpl secBits pE pM e mac (impl secBits pE pM e mac) :=
  fun ke km hke hkm => ⟨fun m hm => law_enc ke km m hke hkm hm, fun w => law_dec ke km w hke hkm⟩

end LawsSec


/-! ### The cost -/

theorem sum_le_list : ∀ L : List ℕ,
    (L.map (· + 11)).sum ≤ 11 * ((L.map unary).map fun a => 2 * a.length + 1).sum
  | [] => by simp
  | l :: L => by
    have := sum_le_list L
    simp only [List.map_cons, List.sum_cons, unary, List.length_replicate]
    omega

theorem sum_le_encFinset (s : Finset ℕ) :
    ((s.sort (· ≤ ·)).map (· + 11)).sum ≤ 11 * (encFinset s).length := by
  rw [encFinset, Glue.length_encodeTuple]
  exact sum_le_list _

/-- Three sequential compositions of four stages of costs `X^2, X^4, X^2, X^4`. -/
theorem chainCost4 (M₂ M₃ M₄ M₅ : Machine) (X : ℕ) (h₂ : M₂.cost ≤ 15923000 * X ^ 2)
    (h₃ : M₃.cost ≤ KM * X ^ 4) (h₄ : M₄.cost ≤ 15923000 * X ^ 2) (h₅ : M₅.cost ≤ KM * X ^ 4) :
    (M₂.andThenLin (M₃.andThenLin (M₄.andThenLin M₅))).cost ≤
      (500000 ^ 3 * KM ^ 2 * 15923000 ^ 2) * X ^ 12 := by
  have c4 : (M₄.andThenLin M₅).cost ≤ 500000 * (15923000 * X ^ 2) * (KM * X ^ 4) :=
    (Machine.cost_andThenLin_le_mul M₄ M₅).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₄) h₅)
  have c3 : (M₃.andThenLin (M₄.andThenLin M₅)).cost ≤
      500000 * (KM * X ^ 4) * (500000 * (15923000 * X ^ 2) * (KM * X ^ 4)) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) c4)
  refine ((Machine.cost_andThenLin_le_mul _ _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) c3)).trans (le_of_eq ?_)
  ring

section CostSec

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- The size parameter: the glue bound and the costs of the cipher and the MAC. -/
def X : ℕ := Nb secBits pE pM e mac + Cipher.cost e + MAC.cost mac

/-- The part of the glue bound fixed by the parameters. -/
def Pp : ℕ := 2 * ((pwA secBits pE pM).length + (pwE pE).length + (pwM pM).length +
    pE.keyLen + pM.keyLen + (encFinset pE.msgLens).length + (encFinset pM.msgLens).length) + 10

variable {secBits pE pM e mac}

theorem cost_pos : 1 ≤ Cipher.cost e + MAC.cost mac := by
  have := (e.machine Cipher.Alg.enc).one_le_cost
  unfold Cipher.cost; unfold Machine.cost at this; omega

theorem Nb_le_X : Nb secBits pE pM e mac ≤ X secBits pE pM e mac := by unfold X; omega

theorem one_le_X : 1 ≤ X secBits pE pM e mac := by
  have := cost_pos (e := e) (mac := mac); unfold X; omega

theorem X_le : X secBits pE pM e mac ≤ (Pp secBits pE pM + 3) * (Cipher.cost e + MAC.cost mac) := by
  have hc := cost_pos (e := e) (mac := mac)
  have hE : (e.machine Cipher.Alg.enc).time + (e.machine Cipher.Alg.dec).time ≤ Cipher.cost e := by
    unfold Cipher.cost; omega
  have hM : (mac.machine MAC.Alg.sign).time + (mac.machine MAC.Alg.verify).time ≤ MAC.cost mac := by
    unfold MAC.cost; omega
  have h1 : X secBits pE pM e mac ≤ Pp secBits pE pM + 3 * (Cipher.cost e + MAC.cost mac) := by
    simp only [X, Nb, Pp]; omega
  nlinarith

theorem cost_machK : (machK secBits pE pM e mac).cost ≤ KM * X secBits pE pM e mac ^ 4 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hNb := Nb_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hN : (pwM pM).length ≤ Nb secBits pE pM e mac := by simp only [Nb]; omega
  refine machCost (shapeKE _ _ _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupKE, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postKE, pcount, DHM.pcount_emitW, pcount_frmN, nn, Prog.length_frame]; omega

theorem cost_machZ : (machZ secBits pE pM e mac).cost ≤ KM * X secBits pE pM e mac ^ 4 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hNb := Nb_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  refine machCost (shapeZE _ _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postZE, pcount, pcount_frmN, pcount_moveN, nn]; omega

theorem cost_machP : (machP secBits pE pM e mac).cost ≤ KM * X secBits pE pM e mac ^ 4 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hNb := Nb_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hsum := sum_le_encFinset pM.msgLens
  have hN : (pwA secBits pE pM).length + (pwM pM).length + pE.keyLen + EtM.tagCap mac +
      (encFinset pM.msgLens).length ≤ Nb secBits pE pM e mac := by
    simp only [Nb, EtM.tagCap]; omega
  refine machCost (shapeP _ _ _ _ _ _ _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · rw [pcount_setupP]; omega
  · rw [pcount_postP]; simp only [nn]; omega

theorem cost_machG : (machG secBits pE pM e mac).cost ≤ KM * X secBits pE pM e mac ^ 4 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hNb := Nb_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hN : (pwE pE).length ≤ Nb secBits pE pM e mac := by simp only [Nb]; omega
  refine machCost (shapeG _ _ _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupG, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · rw [pcount_postG]; simp only [nn]; omega

theorem cost_machY : (machY secBits pE pM e mac).cost ≤ KM * X secBits pE pM e mac ^ 4 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hNb := Nb_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  refine machCost (shapeY _) size_coreT _ _ hX1 ?_ ?_ (by simp only [nn]; omega)
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · rw [pcount_postY]; omega

theorem cost_sub {M : Machine} (h : M.cost ≤ Cipher.cost e + MAC.cost mac) :
    (Carry.onFirst M (nn secBits pE pM e mac)).cost ≤ 15923000 * X secBits pE pM e mac ^ 2 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hNb := Nb_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  exact onFirstCost _ _ _ hX1 (h.trans (by unfold X; omega)) (by simp only [nn]; omega)

theorem cost_encM :
    (encM secBits pE pM e mac).cost ≤
      (500000 * (machA secBits pE pM).cost * (500000 ^ 3 * KM ^ 2 * 15923000 ^ 2)) *
        X secBits pE pM e mac ^ 12 := by
  have hE : (e.machine Cipher.Alg.enc).cost ≤ Cipher.cost e + MAC.cost mac := by
    unfold Cipher.cost Machine.cost; omega
  have hS : (mac.machine MAC.Alg.sign).cost ≤ Cipher.cost e + MAC.cost mac := by
    unfold MAC.cost Machine.cost; omega
  have c := chainCost4 _ _ _ _ _ (cost_sub (secBits := secBits) (pE := pE) (pM := pM) hE)
    (cost_machK (secBits := secBits) (pE := pE) (pM := pM))
    (cost_sub (secBits := secBits) (pE := pE) (pM := pM) hS)
    (cost_machZ (secBits := secBits) (pE := pE) (pM := pM))
  refine (Machine.cost_andThenLin_le_mul _ _).trans ((Nat.mul_le_mul_left _ c).trans
    (le_of_eq ?_))
  ring

theorem cost_decM : (decM secBits pE pM e mac).cost ≤ KE * X secBits pE pM e mac ^ 16 := by
  have hV : (mac.machine MAC.Alg.verify).cost ≤ Cipher.cost e + MAC.cost mac := by
    unfold MAC.cost Machine.cost; omega
  have hD : (e.machine Cipher.Alg.dec).cost ≤ Cipher.cost e + MAC.cost mac := by
    unfold Cipher.cost Machine.cost; omega
  exact chainCost _ _ _ _ _ _ cost_machP (cost_sub (secBits := secBits) (pE := pE) (pM := pM) hV)
    cost_machG (cost_sub (secBits := secBits) (pE := pE) (pM := pM) hD) cost_machY

/-- The constant of the cost bound. -/
noncomputable def costK (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) : ℕ :=
  (500000 * (machA secBits pE pM).cost * (500000 ^ 3 * KM ^ 2 * 15923000 ^ 2) + KE) *
    (Pp secBits pE pM + 3) ^ 16

/-- **The cost of the implementation** is at most `costK · (cost e + cost mac)^16`. -/
theorem cost_le :
    AE.cost (impl secBits pE pM e mac) ≤ costK secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 16 := by
  have hX1 := one_le_X (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have cE := cost_encM (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have cD := cost_decM (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have e12 : X secBits pE pM e mac ^ 12 ≤ X secBits pE pM e mac ^ 16 :=
    Nat.pow_le_pow_right hX1 (by norm_num)
  have hXl := X_le (secBits := secBits) (pE := pE) (pM := pM) (e := e) (mac := mac)
  have hX16 : X secBits pE pM e mac ^ 16 ≤
      (Pp secBits pE pM + 3) ^ 16 * (Cipher.cost e + MAC.cost mac) ^ 16 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hXl 16
  have hsum : AE.cost (impl secBits pE pM e mac) =
      (encM secBits pE pM e mac).cost + (decM secBits pE pM e mac).cost := by
    unfold AE.cost Machine.cost
    rw [machine_enc, machine_dec]
    ring
  rw [hsum, costK]
  set A := 500000 * (machA secBits pE pM).cost * (500000 ^ 3 * KM ^ 2 * 15923000 ^ 2)
  calc (encM secBits pE pM e mac).cost + (decM secBits pE pM e mac).cost
      ≤ A * X secBits pE pM e mac ^ 16 + KE * X secBits pE pM e mac ^ 16 :=
        Nat.add_le_add (cE.trans (Nat.mul_le_mul_left _ e12)) cD
    _ = (A + KE) * X secBits pE pM e mac ^ 16 := by ring
    _ ≤ (A + KE) * ((Pp secBits pE pM + 3) ^ 16 * (Cipher.cost e + MAC.cost mac) ^ 16) :=
        Nat.mul_le_mul_left _ hX16
    _ = (A + KE) * (Pp secBits pE pM + 3) ^ 16 * (Cipher.cost e + MAC.cost mac) ^ 16 := by ring

end CostSec

/-- **Encrypt-then-MAC machines exist** (the corrected form of `Foundations.EtM.impl_exists`,
with the degree `16` of the cost polynomial): for all `e` and `mac`, an AE implementation with the
laws of `E_EtM` and cost at most `K · (cost e + cost mac)^16`, `K` depending only on `λ`, `pE`,
`pM`. -/
theorem impl_exists_poly (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) :
    ∃ K d : ℕ, ∀ (e : Impl Cipher.sig) (mac : Impl MAC.sig), ∃ impl : Impl AE.sig,
      EtM.IsEtMImpl secBits pE pM e mac impl ∧
        AE.cost impl ≤ K * (Cipher.cost e + MAC.cost mac) ^ d :=
  ⟨costK secBits pE pM, 16, fun e mac => ⟨impl secBits pE pM e mac, isEtMImpl, cost_le⟩⟩

end Foundations.EtMM
