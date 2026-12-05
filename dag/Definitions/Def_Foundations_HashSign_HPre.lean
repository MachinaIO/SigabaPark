import Definitions.Def_Foundations_HashSign_HMain
import Definitions.Def_Foundations_HashSign_Cost

/-!
# Hash-and-sign (Theorem 13.1): the preparation machine of `B_H` (`HashSignH.PreSpec`)

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The collision finder `B_H`
(`Def_Foundations_HashSign_HKits`) starts with a preparation machine `Pre`: on
`encodeTuple [paramsWord pH, Λ]` it draws `(pk, sk) ←R G` and outputs the encoded initial state
`encH (st0 Λ (pk, sk)) = encodeTuple [[false], Λ, pk, sk, []]` (`PreLaw`). The machine is

  `preM = A ⨟ ⟨G⟩ ⨟ Z`   (`Machine.andThenLin`, `⟨G⟩ = Carry.onFirst G nn`)

with the 42-tape glue programs (as `genM` of `Def_Foundations_HashSign_Machines`)

* `A` (`setupAP`, `postAP`): drop the frame `paramsWord pH` (`rdN`), output
  `frame (frame pwS) ++ frame Λ` (the input `encodeTuple [pwS]` of `G`, then `Λ` carried along);
* `Z` (`setupZG` of `G'`, `postZP`): on `frame w ++ frame Λ`, parse `w` as `(pk, sk)` (`pairOf`)
  and output `encodeTuple [[false], Λ, pk, sk, []]`.

The bounds are those of `G'` at `λ = 0` (`HashSignM.Nb 0`, `HashSignM.nn 0`; `λ` only enters
through the parameters word of `S'`, which `Pre` does not use). Cost (`cost_preM_le`): at most
`preK · (cost s + cost hI)^10`. Main result: `preSpec : PreSpec pS pH (preK pS pH) 10`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignPre

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM
open Foundations.HashSignM Foundations.HashSignH

/-! ### Stage `A` -/

/-- Drop the first frame (onto the scratch tape `3`). -/
def setupAP (N : ℕ) : Prog 42 := rdN 3 0 4 N

/-- Output `frame (frame pw)`, then the rest of the input. -/
def postAP (pw : List Bool) (nn : ℕ) : Prog 42 :=
  emitW 1 (MultiTapeTM.frame (MultiTapeTM.frame pw)) ⨾ moveN 1 0 nn

theorem out_AP (pw w Λ u : List Bool) (N nn : ℕ) (hw : w.length < N)
    (hΛ : (MultiTapeTM.frame Λ).length ≤ nn) :
    run (postAP pw nn) (run coreT (run (setupAP N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ)) 2 u))) 1 =
      MultiTapeTM.frame (MultiTapeTM.frame pw) ++ MultiTapeTM.frame Λ := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ))
    2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  simp only [setupAP]
  rw [run_rdN (o := 3) (x := 0) (d := 4) (by decide) (by decide) (by decide) w
    (MultiTapeTM.frame Λ) N s0 (by simp [hs0, inputStore]) (hb0 4 (by decide) (by decide)) hw]
  rw [coreT, run_nop]
  simp only [postAP, run_seq]
  rw [run_emitW, run_moveN (o := 1) (x := 0) (by decide)]
  simp [Function.update_apply, hb0 1 (by decide) (by decide), List.take_of_length_le hΛ]

/-! ### Stage `Z` -/

/-- Output `encodeTuple [[false], Λ, pk, sk, []]` (`Λ` on `28`, `pk` on `16`, `sk` on `17`). -/
def postZP (N : ℕ) : Prog 42 :=
  emitW 1 (MultiTapeTM.frame [false]) ⨾ frmN 1 28 N ⨾ frmN 1 16 N ⨾ frmN 1 17 N ⨾
    emitW 1 (MultiTapeTM.frame [])

theorem length_pairOf_le (w : List Bool) :
    (pairOf w).1.length + (pairOf w).2.length ≤ w.length := by
  by_cases h : ∃ c t, w = MultiTapeTM.frame c ++ MultiTapeTM.frame t
  · obtain ⟨c, t, rfl⟩ := h
    rw [pairOf_frame]; simp only [List.length_append, Prog.length_frame]; omega
  · push Not at h
    rw [pairOf_none w h]; simp

theorem out_ZP (w Λ u : List Bool) (N : ℕ) (hw : w.length < N) (hΛ : Λ.length < N) :
    run (postZP N) (run coreT (run (setupZG N) (Function.update (inputStore 0
      (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ)) 2 u))) 1 =
      encodeTuple [[false], Λ, (pairOf w).1, (pairOf w).2, []] := by
  obtain ⟨e1, e28, e29, e30, e31, e16, e17⟩ := run_setupZG w Λ u N hw hΛ
  set s1 := run (setupZG N) (Function.update (inputStore (0 : Fin 42)
      (MultiTapeTM.frame w ++ MultiTapeTM.frame Λ)) 2 u) with hs1
  have hpl := length_pairOf_le w
  rw [coreT, run_nop]
  simp only [postZP, run_seq, run_emitW]
  rw [run_frmN (o := 1) (a := 28) (by decide) N _ (by simp [Function.update_apply, e28]; omega)]
  rw [run_frmN (o := 1) (a := 16) (by decide) N _ (by simp [Function.update_apply, e16]; omega)]
  rw [run_frmN (o := 1) (a := 17) (by decide) N _ (by simp [Function.update_apply, e17]; omega)]
  simp [Function.update_apply, e1, e28, e16, e17, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-! ### Shapes -/

theorem lf_postAP (pw : List Bool) (nn : ℕ) : (postAP pw nn).LoopFree :=
  ⟨lf_emitW' _ _, lf_moveN _ _ _⟩
theorem cf_postAP (pw : List Bool) (nn : ℕ) : (postAP pw nn).CoinFree :=
  cf_seq (cf_emitW _ _) (NumberKit.coinFree_moveN _ _ _)
theorem shapeAP (pw : List Bool) (N nn : ℕ) : Shape 0 (setupAP N) coreT (postAP pw nn)
    (3 * 0 + 1 + pcount (setupAP N)) (pcount (postAP pw nn)) :=
  shapeT (lf_rdN _ _ _ _) (cf_rdN _ _ _ _) (lf_postAP pw nn) (cf_postAP pw nn)

theorem lf_postZP (N : ℕ) : (postZP N).LoopFree :=
  ⟨lf_emitW' _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_emitW' _ _⟩
theorem cf_postZP (N : ℕ) : (postZP N).CoinFree :=
  cf_seq (cf_emitW _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _) (cf_seq (cf_frmN _ _ _)
    (cf_emitW _ _))))
theorem shapeZP (N : ℕ) : Shape 0 (setupZG N) coreT (postZP N)
    (3 * 0 + 1 + pcount (setupZG N)) (pcount (postZP N)) :=
  shapeT (lf_setupZG N) (cf_setupZG N) (lf_postZP N) (cf_postZP N)

/-! ### The machine -/

section Mach

variable (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- Stage `A`. -/
noncomputable def machAP : Machine :=
  machB 0 (setupAP (Nb 0 pS pH s hI)) coreT (postAP (pwS pS) (nn 0 pS pH s hI)) (nn 0 pS pH s hI)

/-- Stage `Z`. -/
noncomputable def machZP : Machine :=
  machB 0 (setupZG (Nb 0 pS pH s hI)) coreT (postZP (Nb 0 pS pH s hI)) (nn 0 pS pH s hI)

/-- **The preparation machine** `A ⨟ ⟨G⟩ ⨟ Z`. -/
noncomputable def preM : Machine :=
  (machAP pS pH s hI).andThenLin
    ((Carry.onFirst (s.machine Signature.Alg.keyGen) (nn 0 pS pH s hI)).andThenLin
      (machZP pS pH s hI))

end Mach

variable {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig}

/-- **The law of the preparation machine.** -/
theorem preLaw : PreLaw pS pH s hI (preM pS pH s hI) := by
  intro Λ hΛ
  have hΛl := len_setup_le pH hI hΛ
  set N := Nb 0 pS pH s hI with hN
  set n := nn 0 pS pH s hI with hn
  have hn8 : n = 8 * N := rfl
  have hNdef := Nb_def (secBits := 0) (pS := pS) (pH := pH) (s := s) (hI := hI)
  rw [← hN] at hNdef
  have hx : encodeTuple [CRHash.paramsWord pH, Λ] =
      MultiTapeTM.frame (pwH pH) ++ MultiTapeTM.frame Λ := by
    simp [pwH, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [hx, preM, Machine.run_andThenLin, machAP, run_machB_zero (shapeAP _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_AP (pwS pS) (pwH pH) Λ [] N n (by omega) (by simp only [Prog.length_frame]; omega),
    PMF.pure_bind, Machine.run_andThenLin, Carry.run_onFirst _ n _ _ (by
      simp only [List.length_append, Prog.length_frame]; omega), PMF.bind_map,
    Signature.keyGen, out2, Impl.run, PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_map]
  simp only [List.nil_append, Prog.encodeTuple_single, pwS]
  apply Probability.PMF.bind_congr_on_support
  intro wg hwg
  have hgl := length_le_time_of_mem _ _ _ hwg
  simp only [Function.comp_apply]
  rw [machZP, run_machB_zero (shapeZP _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_ZP wg Λ [] N (by omega) (by omega)]
  have h2' : (Signature.sig Signature.Alg.keyGen).outputs.length = 2 := by decide
  simp only [h2']
  rfl

/-! ### The cost -/

/-- The constant of the cost bound. -/
def preK (pS : Signature.Params) (pH : CRHash.Params) : ℕ :=
  500000 * KM * (500000 * 15923000 * KM) * (Pp 0 pS pH + 3) ^ 10

/-- **The cost of the preparation machine.** -/
theorem cost_preM_le :
    (preM pS pH s hI).cost ≤ preK pS pH * (Signature.cost s + CRHash.cost hI) ^ 10 := by
  have hNb := Nb_le_X (secBits := 0) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hX1 := one_le_X (secBits := 0) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hw2 := len_pwS_le (secBits := 0) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hG : (s.machine Signature.Alg.keyGen).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold Signature.cost Machine.cost; omega
  set X := HashSignM.X 0 pS pH s hI with hXd
  have cA : (machAP pS pH s hI).cost ≤ KM * X ^ 4 := stageCost (shapeAP _ _ _) (by
      simp only [setupAP, pcount, pcount_rdN]; omega)
    (by simp only [postAP, pcount, DHM.pcount_emitW, pcount_moveN, HashSignM.nn, Prog.length_frame]; omega)
  have cZ : (machZP pS pH s hI).cost ≤ KM * X ^ 4 := stageCost (shapeZP _) (by
      simp only [setupZG, pcount, pcount_rdN, EtMM.pcount_pairP, Prog.nop]; omega)
    (by simp only [postZP, pcount, DHM.pcount_emitW, pcount_frmN, Prog.length_frame,
      List.length_cons, List.length_nil]; omega)
  have cG := cost_sub (secBits := 0) (pS := pS) (pH := pH) hG
  rw [← hXd] at cG
  have c2 : ((Carry.onFirst (s.machine Signature.Alg.keyGen) (nn 0 pS pH s hI)).andThenLin
      (machZP pS pH s hI)).cost ≤ 500000 * (15923000 * X ^ 2) * (KM * X ^ 4) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ cG) cZ)
  have c1 : (preM pS pH s hI).cost ≤
      500000 * (KM * X ^ 4) * (500000 * (15923000 * X ^ 2) * (KM * X ^ 4)) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ cA) c2)
  have hXl := X_le (secBits := 0) (pS := pS) (pH := pH) (s := s) (hI := hI)
  rw [← hXd] at hXl
  have hX10 : X ^ 10 ≤ (Pp 0 pS pH + 3) ^ 10 * (Signature.cost s + CRHash.cost hI) ^ 10 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hXl 10
  calc (preM pS pH s hI).cost
      ≤ 500000 * (KM * X ^ 4) * (500000 * (15923000 * X ^ 2) * (KM * X ^ 4)) := c1
    _ = 500000 * KM * (500000 * 15923000 * KM) * X ^ 10 := by ring
    _ ≤ 500000 * KM * (500000 * 15923000 * KM) *
        ((Pp 0 pS pH + 3) ^ 10 * (Signature.cost s + CRHash.cost hI) ^ 10) :=
        Nat.mul_le_mul_left _ hX10
    _ = preK pS pH * (Signature.cost s + CRHash.cost hI) ^ 10 := by unfold preK; ring

/-- **The preparation machines** (`PreSpec`). -/
theorem preSpec (pS : Signature.Params) (pH : CRHash.Params) : PreSpec pS pH (preK pS pH) 10 :=
  fun _ _ => ⟨_, preLaw, cost_preM_le⟩

end Foundations.HashSignPre
