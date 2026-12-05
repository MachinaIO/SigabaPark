import Definitions.Def_Foundations_CramerShoup_MBase

/-!
# Multiply-and-exponentiate stage shared by Cramer–Shoup encryption and decryption

Given three frames containing a multiplier, a base, and an exponent word, the
machine replaces the frames by their modular product and retains the suffix.
The exponent may be a hash result of any length below the stage bound.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM SchnorrImpl
open ElGamalM

variable (C : CramerShoup.Comp)

def groupSetup : Prog 42 :=
  setupC C.P ⨾ rd 11 C.P.width [false] ⨾ rd 10 C.P.width [false] ⨾ rdN 12 0 18 (Nb C)

def groupCore : Prog 42 := map uVB ModArith.powModP

def groupPost : Prog 42 := outG 1 18 C.P.width ⨾ NumberKit.moveN 1 0 (nn C)

theorem groupShape : ShapeX 0 (groupSetup C) groupCore (groupPost C)
    (1 + pcount (groupSetup C)) (pcount (groupPost C)) where
  lf_setup := ⟨lf_setupC _, lf_rd _ _ _, lf_rd _ _ _, lf_rdN _ _ _ _⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_rd _ _ _) (cf_rdN _ _ _ _)))
  wf_setup := wf_of_lf _ ⟨lf_setupC _, lf_rd _ _ _, lf_rd _ _ _, lf_rdN _ _ _ _⟩
  ng_core := rfl
  wf_core := WF.map uVB_inj ModArith.wf_powModP
  tbC_core := by simp only [groupCore, Prog.tbC_map, ModArith.tbC_powModP]; decide
  tbD_core := by simp only [groupCore, Prog.tbD_map, ModArith.tbD_powModP]; decide
  lf_post := ⟨lf_outG _ _ _, ElG.lf_moveN _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (NumberKit.coinFree_moveN _ _ _)
  wf_post := ⟨wf_outG _ _ _, NumberKit.wf_moveN _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def groupM : Machine := machB 0 (groupSetup C) groupCore (groupPost C) (nn C)

theorem deterministic_groupM : (groupM C).Deterministic := deterministic_machBX (groupShape C) _

theorem cost_groupM (t : ℕ) : (groupM C).cost ≤ KMX * X C t ^ 4 := by
  have hn := nn_le C t
  have hN := Nb_le C t
  have h1 := one_le_X C t
  have hw : C.P.width ≤ X C t := by unfold X; omega
  apply machCostX (groupShape C)
  · simp only [groupCore, Prog.size_map, (ModArith.bounds_powModP 0).2.2]; decide
  · exact h1
  · simp only [groupSetup, pcount, pcount_setupC, pcount_rd, pcount_rdN, List.length_singleton]; omega
  · simp only [groupPost, pcount, pcount_outG, ElG.pcount_moveN]; omega
  · omega

def powInput (seed base exp carry : List Bool) : List Bool :=
  MultiTapeTM.frame seed ++ (MultiTapeTM.frame base ++ (MultiTapeTM.frame exp ++ carry))

theorem run_groupM (hv : C.P.Valid) (seed base exp carry : List Bool)
    (hs : seed.length = C.P.width) (hb : base.length = C.P.width)
    (hsv : val seed < C.P.p) (hbv : val base < C.P.p) (he : exp.length < Nb C)
    (hx : (powInput seed base exp carry).length ≤ nn C) :
    (groupM C).run (powInput seed base exp carry) = PMF.pure
      (MultiTapeTM.frame (toBits C.P.width (val seed * val base ^ val exp % C.P.p)) ++ carry) := by
  rw [groupM, run_machBX_zero_of_le (groupShape C) _ _ hx]
  let s := run (setupC C.P) (Function.update (inputStore 0 (powInput seed base exp carry)) 2 [])
  have hi : Init C.P s (powInput seed base exp carry) [] := init_setupC _ _ _
  rw [groupSetup, run_seq, run_seq, run_seq]
  change PMF.pure (run _ (run _ (run _ (run _ (run _ s)))) 1) = _
  rw [run_rd (o := 11) (by decide) _ seed _ [false] hi.t0 _ hs, hi.blank 11 (by decide),
    List.nil_append]
  let s1 := Function.update (Function.update s 0 (MultiTapeTM.frame base ++ (MultiTapeTM.frame exp ++ carry)))
    (11 : Fin 42) (seed ++ [false])
  change PMF.pure (run _ (run _ (run _ (run _ s1))) 1) = _
  rw [run_rd (o := 10) (by decide) s1 base (MultiTapeTM.frame exp ++ carry) [false] (by simp [s1]) _ hb,
    show s1 10 = [] by simp [s1, hi.blank 10 (by decide)], List.nil_append]
  let s2 := Function.update (Function.update s1 0 (MultiTapeTM.frame exp ++ carry)) (10 : Fin 42) (base ++ [false])
  change PMF.pure (run _ (run _ (run _ s2)) 1) = _
  rw [run_rdN (o := 12) (by decide) (by decide) (by decide) exp carry _ s2 (by simp [s2])
    (by simp [s2, s1, hi.blank 18 (by decide)]) he,
    show s2 12 = [] by simp [s2, s1, hi.blank 12 (by decide)], List.nil_append]
  let s3 := Function.update (Function.update s2 (12 : Fin 42) exp) 0 carry
  have hB : Blank19 s3 := (((((hi.blank19.update (by decide) _).update (by decide) _).update
    (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _
  have hC : Consts C.P s3 := (((((hi.consts.update (by decide) _).update (by decide) _).update
    (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _
  have e10 : s3 10 = base ++ [false] := by simp [s3, s2]
  have e11 : s3 11 = seed ++ [false] := by simp [s3, s2, s1]
  have e12 : s3 12 = exp := by simp [s3]
  change PMF.pure (run _ (run groupCore s3) 1) = _
  rw [groupCore, run_pow uVB_inj uVB_sc s3 hB C.P.p
    (by change val (s3 5) = _; rw [hC.h5, DHImpl.val_Mw hv])
    (by change (s3 5).length = _; rw [hC.h5]; simp) (DHImpl.two_p_le hv)
    (by change (s3 10).length = _; simp [e10, hb, DHImpl.W])
    (by change (s3 11).length = _; simp [e11, hs, DHImpl.W])
    (by change val (s3 10) < _; simpa [e10, val_append_false] using hbv)
    (by change val (s3 11) < _; simpa [e11, val_append_false] using hsv)]
  change PMF.pure (run _ (Function.update s3 18
    (toBits (W C) (val (s3 11) * val (s3 10) ^ val (s3 12) % C.P.p))) 1) = _
  rw [e10, e11, e12, val_append_false, val_append_false, groupPost, run_seq,
    run_outG (by decide) _ _ (by simp [length_toBits, DHImpl.W]), NumberKit.run_moveN (by decide)]
  have hcarry : carry.length ≤ nn C := by simp only [powInput, List.length_append] at hx; omega
  simp [s3, s2, s1, hi.t1, DHImpl.take_W, List.take_of_length_le hcarry]

theorem run_groupM_elt (hv : C.P.Valid) (s b : ℕ) (exp carry : List Bool) (he : exp.length < Nb C)
    (hx : (powInput (C.P.elt s) (C.P.elt b) exp carry).length ≤ nn C) :
    (groupM C).run (powInput (C.P.elt s) (C.P.elt b) exp carry) = PMF.pure
      (MultiTapeTM.frame (C.P.elt ((s+b*val exp)%C.P.q)) ++ carry) := by
  rw [run_groupM C hv _ _ _ _ (length_elt _) (length_elt _)
    (by rw [val_elt hv]; exact Nat.mod_lt _ (p_pos hv))
    (by rw [val_elt hv]; exact Nat.mod_lt _ (p_pos hv)) he hx, val_elt hv, val_elt hv]
  rw [← Nat.mul_mod_mod, pow_elt hv, mul_elt hv, Nat.add_mod_mod, elt_eq_toBits]

end Foundations.CSM
