import Definitions.Def_Foundations_RSATDF_MachFSI_F

/-!
# The RSA machine `I(sk, y) = y^d mod n`

Boneh–Shoup v0.6, Section 10.3: the inversion algorithm of the RSA trapdoor function, as the
42-tape machine `SchnorrM.machB 0 (setupI …) core (post (2ℓ)) nI` (no coins: deterministic), with
the **bounded loader**, so that it runs within its clock on every input word.

* `setupIA`: skip the parameters frame, read the first `2ℓ` bits of the secret-key frame
  (`pairsN`: the modulus `n`, padded to `W = 2ℓ + 1` bits) onto tape `3` and the remaining
  `dWidth` bits (`d`) onto tape `5`, then `setC` (`4 := 1 mod n`).
* `setupI`: `setupIA`, then `unframeN 6 0 (2ℓ)`: read (at most) `2ℓ` payload bits of the next
  frame onto tape `6`. On a malformed or short `y` this reads *some* word; the core reduces it
  modulo `n` (`mulModP` accepts a multiplier word of any length), so the output is always the
  `2ℓ`-bit word of some `z < n` (`out_I_any`). On `y = natWord (2ℓ) v` it reads `v`
  (`out_I`), and the output is `v^d mod n`.
* For `T = 0` the inverter is the constant machine `machZ` printing the word of `0`.

Cost: `time + descLen ≤ costF · (ℓ + T + λ + size e + 1)^4` (`machI_exists_aux`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.RSATDF.FSI

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM Foundations RSA MachCommon

/-! ### The setup of `I` -/

/-- Skip the parameters, `3 := n ++ 0` and `5 := d` from the key frame, `4 := 1 mod n`. -/
def setupIA (L dW Fp : ℕ) : Prog 42 :=
  NumberKit.dropN 0 Fp ⨾ pairsN 3 0 L ⨾ NumberKit.emitW 3 [false] ⨾ unframeN 5 0 dW ⨾ setC L

/-- `setupIA`, then read at most `2ℓ` payload bits of `y` onto tape `6`. -/
def setupI (L dW Fp : ℕ) : Prog 42 := setupIA L dW Fp ⨾ unframeN 6 0 L

theorem state_IA (L dW n d Fp : ℕ) (pw r : List Bool) (hFp : Fp = (MultiTapeTM.frame pw).length)
    (hL : 1 < 2 ^ L) (hn : n < 2 ^ L) :
    let s := run (setupIA L dW Fp) (Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame pw ++ MultiTapeTM.frame (toBits L n ++ toBits dW d) ++ r)) 2 [])
    Blank19 s ∧ s 0 = r ∧ s 1 = [] ∧ s 3 = toBits L n ++ [false] ∧ s 4 = cw L n ∧
      s 5 = toBits dW d ∧ s 6 = [] := by
  intro s
  set s0 := Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame pw ++ MultiTapeTM.frame (toBits L n ++ toBits dW d) ++ r)) 2 [] with hs0
  have hB0 : Blank19 s0 := blank_init _
  have b1 : s0 1 = [] := by simp [hs0, inputStore]
  have b3 : s0 3 = [] := by simp [hs0, inputStore]
  have b4 : s0 4 = [] := by simp [hs0, inputStore]
  have b5 : s0 5 = [] := by simp [hs0, inputStore]
  have b6 : s0 6 = [] := by simp [hs0, inputStore]
  have b7 : s0 7 = [] := by simp [hs0, inputStore]
  have e0 : s0 0 = MultiTapeTM.frame pw ++ (MultiTapeTM.frame (toBits L n ++ toBits dW d) ++ r) := by
    simp [hs0, inputStore]
  set s1 := run (NumberKit.dropN 0 Fp) s0 with hs1
  have h1 : s1 = Function.update s0 0 (MultiTapeTM.frame (toBits L n ++ toBits dW d) ++ r) :=
    SchnorrImpl.run_skip s0 pw _ e0 Fp hFp
  set s2 := run (pairsN 3 0 L) s1 with hs2
  have h2 : s2 = Function.update (Function.update s1 3 (s1 3 ++ toBits L n)) 0
      (MultiTapeTM.frame (toBits dW d) ++ r) := by
    have := run_pairsN (o := (3 : Fin 42)) (x := 0) (by decide) (toBits L n)
      (MultiTapeTM.frame (toBits dW d) ++ r) s1 (by rw [h1]; simp [frame_append_eq])
    rw [length_toBits] at this; exact this
  set s3 := run (NumberKit.emitW 3 [false]) s2 with hs3
  have h3 : s3 = Function.update s2 3 (s2 3 ++ [false]) := NumberKit.run_emitW _ _ _
  set s4 := run (unframeN 5 0 dW) s3 with hs4
  have h4 : s4 = Function.update (Function.update s3 5 (s3 5 ++ toBits dW d)) 0 r := by
    have := DHM.run_unframeN (o := (5 : Fin 42)) (x := 0) (by decide) (toBits dW d) r s3
      (by rw [h3, h2]; simp)
    rw [length_toBits] at this; exact this
  have hB4 : Blank19 s4 := by
    rw [h4, h3, h2, h1]
    exact ((((hB0.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _ |>.update (by decide) _
  have f0 : s4 0 = r := by rw [h4]; simp
  have f1 : s4 1 = [] := by rw [h4, h3, h2, h1]; simp [b1]
  have f3 : s4 3 = toBits L n ++ [false] := by rw [h4, h3, h2, h1]; simp [b3]
  have f4 : s4 4 = [] := by rw [h4, h3, h2, h1]; simp [b4]
  have f5 : s4 5 = toBits dW d := by rw [h4, h3, h2, h1]; simp [b5]
  have f6 : s4 6 = [] := by rw [h4, h3, h2, h1]; simp [b6]
  have f7 : s4 7 = [] := by rw [h4, h3, h2, h1]; simp [b7]
  have hset : s = run (setC L) s4 := rfl
  rw [hset, run_setC L n hL hn s4 f3 f4 f7]
  refine ⟨((hB4.update (by decide) _).update (by decide) _).update (by decide) _, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> simp [f0, f1, f3, f5, f6]

/-- **The output of `I` on every remaining input `r`** (after the parameters and the key): the
`2ℓ`-bit word of `([6]^d mod n)`, where tape `6` holds whatever `unframeN` read from `r`. -/
theorem out_I_gen (L dW n d Fp : ℕ) (pw r : List Bool) (hFp : Fp = (MultiTapeTM.frame pw).length)
    (hL : 1 < 2 ^ L) (hn1 : 1 ≤ n) (hn : n < 2 ^ L) (hd : d < 2 ^ dW) :
    let s := run (setupIA L dW Fp) (Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame pw ++ MultiTapeTM.frame (toBits L n ++ toBits dW d) ++ r)) 2 [])
    run (post L) (run core (run (unframeN 6 0 L) s)) 1 =
      encodeTuple [toBits L (val (run (unframeN 6 0 L) s 6) ^ d % n)] := by
  intro s
  obtain ⟨hB, -, h1, h3, h4, h5, -⟩ := state_IA L dW n d Fp pw r hFp hL hn
  set s' := run (unframeN 6 0 L) s with hs'
  have o : ∀ j : Fin 42, j ≠ 6 → j ≠ 0 → s' j = s j := fun j a b =>
    SchnorrImpl.unframeN_other a b L s
  have hB' : Blank19 s' := fun i hi => by
    rw [o i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)]; exact hB i hi
  have g3 : s' 3 = toBits L n ++ [false] := by rw [o 3 (by decide) (by decide)]; exact h3
  have g4 : s' 4 = cw L n := by rw [o 4 (by decide) (by decide)]; exact h4
  have g5 : s' 5 = toBits dW d := by rw [o 5 (by decide) (by decide)]; exact h5
  have g1 : s' 1 = [] := by rw [o 1 (by decide) (by decide)]; exact h1
  obtain ⟨c10, c1⟩ := run_core s' hB' n (L + 1) hn1 (by rw [pow_succ]; omega)
    (by rw [g3, length_pad1]) (by rw [g3, val_pad1 hn]) (by rw [g4, length_cw])
    (by rw [g4, val_cw L n hL hn1])
  rw [run_post_out L (L + 1) _ (by omega) _ (by rw [c1, g1]) c10, g5,
    ModArith.toBits_lt_val hd]

/-- On `y = natWord (2ℓ) v` the register `6` holds `v`. -/
theorem read_y (L dW n d Fp : ℕ) (pw : List Bool) (v : ℕ)
    (hFp : Fp = (MultiTapeTM.frame pw).length) (hL : 1 < 2 ^ L) (hn : n < 2 ^ L) :
    let s := run (setupIA L dW Fp) (Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame pw ++ MultiTapeTM.frame (toBits L n ++ toBits dW d) ++
        MultiTapeTM.frame (toBits L v))) 2 [])
    run (unframeN 6 0 L) s 6 = toBits L v := by
  intro s
  obtain ⟨-, h0, -, -, -, -, h6⟩ := state_IA L dW n d Fp pw (MultiTapeTM.frame (toBits L v)) hFp hL hn
  have := DHM.run_unframeN (o := (6 : Fin 42)) (x := 0) (by decide) (toBits L v) [] s
    (by rw [List.append_nil]; exact h0)
  rw [length_toBits] at this
  rw [this, Function.update_of_ne (by decide), Function.update_self, show s 6 = [] from h6]; rfl

/-! ### The constant machine for `T = 0` -/

/-- `10 := 0`. -/
def setupZ (L : ℕ) : Prog 42 := NumberKit.emitW 10 (toBits (L + 1) 0)
/-- A no-op core. -/
def coreZ : Prog 42 := .prim (.copy 1 1)

theorem out_Z (L : ℕ) (x : List Bool) :
    run (post L) (run coreZ (run (setupZ L) (Function.update (inputStore (0 : Fin 42) x) 2 []))) 1 =
      encodeTuple [toBits L 0] := by
  apply run_post_out L (L + 1) 0 (by omega)
  · simp [coreZ, setupZ, NumberKit.run_emitW, run_prim, Prim.apply, inputStore]
  · simp [coreZ, setupZ, NumberKit.run_emitW, run_prim, Prim.apply, inputStore]

theorem shape_Z (L : ℕ) : Shape 0 (setupZ L) coreZ (post L) (L + 4) (BF L) where
  lf_setup := lf_emitW _ _
  cf_setup := NumberKit.coinFree_emitW _ _
  wf_setup := NumberKit.wf_emitW _ _
  ng_core := rfl
  wf_core := trivial
  tbC_core := by decide
  tbD_core := by decide
  lf_post := lf_post L
  cf_post := cf_post L
  wf_post := wf_post L
  pc_pre := by simp [setupZ, pcount_emitW]; omega
  pc_post := by rw [pcount_post, BF]

theorem size_coreZ : coreZ.size ≤ 62000 := by decide

/-! ### The machine `I` and its cost -/

/-- The input bound of `I`: parameters, key and a `2ℓ`-bit frame. -/
def nI (tp : TDF.Params) (L dW : ℕ) : ℕ := Fpw tp + 4 * L + 2 * dW + 2
/-- A bound on the primitives of the setup of `I`. -/
def AI (tp : TDF.Params) (L dW : ℕ) : ℕ := Fpw tp + 9 * L + 3 * dW + 20

theorem shape_I (tp : TDF.Params) (L dW : ℕ) :
    Shape 0 (setupI L dW (Fpw tp)) core (post L) (AI tp L dW) (BF L) where
  lf_setup := ⟨⟨lf_dropN _ _, lf_pairsN _ _ _, lf_emitW _ _, lf_unframeN _ _ _, lf_setC L⟩,
    lf_unframeN _ _ _⟩
  cf_setup := SchnorrImpl.cf_seq (SchnorrImpl.cf_seq (NumberKit.coinFree_dropN _ _)
    (SchnorrImpl.cf_seq (cf_pairsN _ _ _) (SchnorrImpl.cf_seq (NumberKit.coinFree_emitW _ _)
    (SchnorrImpl.cf_seq (cf_unframeN _ _ _) (cf_setC L))))) (cf_unframeN _ _ _)
  wf_setup := ⟨⟨NumberKit.wf_dropN _ _, wf_pairsN _ _ _, NumberKit.wf_emitW _ _,
    wf_unframeN _ _ _, wf_setC L⟩, wf_unframeN _ _ _⟩
  ng_core := ng_core
  wf_core := wf_core
  tbC_core := by rw [tbC_core]; norm_num
  tbD_core := le_of_eq tbD_core
  lf_post := lf_post L
  cf_post := cf_post L
  wf_post := wf_post L
  pc_pre := by
    simp only [setupI, setupIA, pcount, DHM.pcount_dropN, pcount_pairsN, pcount_emitW,
      DHM.pcount_unframeN, pcount_setC, List.length_singleton, AI]
    omega
  pc_post := by rw [pcount_post, BF]

/-- The machine `I` (for `T ≥ 1`). -/
noncomputable def machI (tp : TDF.Params) (rp : RSA.Params) : Machine :=
  machB 0 (setupI (2 * rp.primeBits) (dWidth rp) (Fpw tp)) core (post (2 * rp.primeBits))
    (nI tp (2 * rp.primeBits) (dWidth rp))

/-- The constant machine printing the word of `0` (for `T = 0`). -/
noncomputable def machZ (tp : TDF.Params) (rp : RSA.Params) : Machine :=
  machB 0 (setupZ (2 * rp.primeBits)) coreZ (post (2 * rp.primeBits))
    (nI tp (2 * rp.primeBits) (dWidth rp))

theorem run_machZ (tp : TDF.Params) (rp : RSA.Params) (x : List Bool) :
    (machZ tp rp).run x = PMF.pure (encodeTuple [toBits (2 * rp.primeBits) 0]) := by
  rw [machZ, run_machB (shape_Z _), BitString.uniformList_zero, PMF.pure_map, out_Z]

theorem run_machI_gen (tp : TDF.Params) (rp : RSA.Params) (hℓ : 3 ≤ rp.primeBits) (n dd : ℕ)
    (y : List Bool) (hn1 : 1 ≤ n) (hn : n < 2 ^ (2 * rp.primeBits)) (hd : dd < 2 ^ dWidth rp) :
    ∃ z, z < n ∧ (machI tp rp).run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, y]) =
      PMF.pure (encodeTuple [toBits (2 * rp.primeBits) z]) ∧
      ∀ v, v < n → y = toBits (2 * rp.primeBits) v → z = v ^ dd % n := by
  have hL : 1 < 2 ^ (2 * rp.primeBits) := Nat.one_lt_two_pow (by omega)
  set L := 2 * rp.primeBits
  have hx : encodeTuple [TDF.paramsWord tp, skWord rp n dd, y] =
      MultiTapeTM.frame (TDF.paramsWord tp) ++ MultiTapeTM.frame (toBits L n ++
        toBits (dWidth rp) dd) ++ MultiTapeTM.frame y := by
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, skWord, natWord_eq_toBits, L]
  have hlen : (MultiTapeTM.frame (TDF.paramsWord tp) ++ MultiTapeTM.frame (toBits L n ++
      toBits (dWidth rp) dd)).length ≤ nI tp L (dWidth rp) + 1 := by
    simp [Prog.length_frame, nI, Fpw]; omega
  set r := (MultiTapeTM.frame y).take (nI tp L (dWidth rp) + 1 - (MultiTapeTM.frame
    (TDF.paramsWord tp) ++ MultiTapeTM.frame (toBits L n ++ toBits (dWidth rp) dd)).length)
    with hr
  have htake : (encodeTuple [TDF.paramsWord tp, skWord rp n dd, y]).take
      (nI tp L (dWidth rp) + 1) = MultiTapeTM.frame (TDF.paramsWord tp) ++
        MultiTapeTM.frame (toBits L n ++ toBits (dWidth rp) dd) ++ r := by
    rw [hx, SchnorrImpl.take_app_ge hlen]
  set s := run (setupIA L (dWidth rp) (Fpw tp)) (Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame (TDF.paramsWord tp) ++ MultiTapeTM.frame (toBits L n ++
        toBits (dWidth rp) dd) ++ r)) 2 []) with hs
  refine ⟨val (run (unframeN 6 0 L) s 6) ^ dd % n, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · rw [machI, run_machB (shape_I _ _ _), BitString.uniformList_zero, PMF.pure_map, htake]
    exact congrArg PMF.pure (out_I_gen L (dWidth rp) n dd (Fpw tp) (TDF.paramsWord tp) r rfl hL
      hn1 hn hd)
  · intro v hvn hv
    have hr' : r = MultiTapeTM.frame (toBits L v) := by
      rw [hr, hv, List.take_of_length_le]
      simp [Prog.length_frame, nI, Fpw]; omega
    have h6 := read_y L (dWidth rp) n dd (Fpw tp) (TDF.paramsWord tp) v rfl hL hn
    rw [← hr'] at h6
    rw [show run (unframeN 6 0 L) s 6 = toBits L v from h6, ModArith.toBits_lt_val (by omega)]

theorem machI_exists_aux : ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ),
    3 ≤ rp.primeBits →
    ∃ M : Machine, M.Deterministic ∧
      M.time + M.descLen ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d ∧
      (∀ n dd v : ℕ, 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → dd < 2 ^ dWidth rp → v < n →
        M.run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, natWord (2 * rp.primeBits) v]) =
          PMF.pure (encodeTuple [natWord (2 * rp.primeBits) (if T = 0 then 0 else v ^ dd % n)])) ∧
      (∀ (n dd : ℕ) (y : List Bool), 1 ≤ n → n < 2 ^ (2 * rp.primeBits) → dd < 2 ^ dWidth rp →
        ∃ z, z < n ∧ (T = 0 → z = 0) ∧
          M.run (encodeTuple [TDF.paramsWord tp, skWord rp n dd, y]) =
            PMF.pure (encodeTuple [natWord (2 * rp.primeBits) z])) := by
  refine ⟨costF, 4, fun tp rp T hℓ => ?_⟩
  set X := rp.primeBits + T + tp.secBits + rp.e.size + 1 with hX
  have hF := Fpw_eq tp
  have hdW : dWidth rp = 2 * rp.primeBits + rp.e.size := rfl
  have hZ1 : nI tp (2 * rp.primeBits) (dWidth rp) + (2 * rp.primeBits + 4) +
      BF (2 * rp.primeBits) + 2 ≤ 100 * X := by
    simp only [nI, BF]; omega
  have hZ2 : 60 * (2 * rp.primeBits + 4) + 60 * BF (2 * rp.primeBits) + 62000 +
      nI tp (2 * rp.primeBits) (dWidth rp) + 5 ≤ 70000 * X := by
    simp only [nI, BF]; omega
  have hI1 : nI tp (2 * rp.primeBits) (dWidth rp) + AI tp (2 * rp.primeBits) (dWidth rp) +
      BF (2 * rp.primeBits) + 2 ≤ 100 * X := by
    simp only [nI, AI, BF]; omega
  have hI2 : 60 * AI tp (2 * rp.primeBits) (dWidth rp) + 60 * BF (2 * rp.primeBits) + 62000 +
      nI tp (2 * rp.primeBits) (dWidth rp) + 5 ≤ 70000 * X := by
    simp only [nI, AI, BF]; omega
  by_cases hT : T = 0
  · refine ⟨machZ tp rp, deterministic_machB (shape_Z _) _,
      cost_assembly (SchnorrImpl.mach_cost_le (shape_Z _) size_coreZ _ _ _ hZ1 hZ2) rfl, ?_, ?_⟩
    · intro n dd v _ _ _ _
      rw [run_machZ, if_pos hT, natWord_eq_toBits]
    · intro n dd y hn1 _ _
      exact ⟨0, by omega, fun _ => rfl, by rw [run_machZ, natWord_eq_toBits]⟩
  · refine ⟨machI tp rp, deterministic_machB (shape_I _ _ _) _,
      cost_assembly (SchnorrImpl.mach_cost_le (shape_I _ _ _) size_core _ _ _ hI1 hI2) rfl, ?_, ?_⟩
    · intro n dd v hn1 hn hd hvn
      obtain ⟨z, -, hrun, hv⟩ := run_machI_gen tp rp hℓ n dd (natWord (2 * rp.primeBits) v) hn1
        hn hd
      rw [if_neg hT, hrun, hv v hvn (natWord_eq_toBits _ _), natWord_eq_toBits]
    · intro n dd y hn1 hn hd
      obtain ⟨z, hz, hrun, -⟩ := run_machI_gen tp rp hℓ n dd y hn1 hn hd
      exact ⟨z, hz, fun h => absurd h hT, by rw [hrun, natWord_eq_toBits]⟩

end Foundations.RSATDF.FSI
