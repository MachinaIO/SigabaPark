import Definitions.Def_Foundations_CramerShoup_KeyDraw

/-!
# Public-key exponentiation for Cramer–Shoup

Each key component is computed from three fixed-width fields of the sampled
key tape. The machine appends the group element to that tape so subsequent
components can read the same fields.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM SchnorrImpl

variable (C : CramerShoup.Comp)

/-- Load a framed exponent at a bit offset. An absent offset denotes zero. -/
def loadExp (j : Fin 42) : Option ℕ → Prog 42
  | none => NumberKit.emitW j (ex C 0)
  | some off => .prim (.copy 18 0) ⨾ NumberKit.dropN 18 off ⨾
      unframeN j 18 (W C) ⨾ .prim (.clear 18)

def FieldAt (x : List Bool) (o : Option ℕ) (v : ℕ) : Prop :=
  match o with
  | none => v = 0
  | some off => ∃ tail, x.drop off = MultiTapeTM.frame (ex C v) ++ tail

theorem run_loadExp {j : Fin 42} (hj : j ≠ 18) (s : Store 42) (ho : s j = []) (hb : s 18 = [])
    {o : Option ℕ} {v : ℕ} (h : FieldAt C (s 0) o v) :
    run (loadExp C j o) s = Function.update s j (ex C v) := by
  cases o with
  | none =>
    change v = 0 at h
    subst v
    simp [loadExp, NumberKit.run_emitW, ho]
  | some n =>
    obtain ⟨tail, ht⟩ := h
    simp only [loadExp, run_seq, run_prim, Prim.apply, NumberKit.run_dropN]
    rw [← show (ex C v).length = W C from length_toBits _ _,
        run_unframeN hj (ex C v) tail _ (by simpa using ht)]
    funext i
    by_cases hi : i = 18
    · subst i; simp [hj.symm, hb]
    · by_cases hij : i = j
      · subst i; simp [hj, ho]
      · simp [hi, hij]

theorem lf_loadExp (j : Fin 42) (o : Option ℕ) : (loadExp C j o).LoopFree := by
  cases o with
  | none => exact lf_emitW _ _
  | some _ => exact ⟨trivial, DHM.lf_dropN _ _, lf_unframeN _ _ _, trivial⟩

theorem cf_loadExp (j : Fin 42) (o : Option ℕ) : (loadExp C j o).CoinFree := by
  cases o with
  | none => exact NumberKit.coinFree_emitW _ _
  | some n =>
    exact cf_seq (by rfl) (cf_seq (NumberKit.coinFree_dropN _ _)
      (cf_seq (cf_unframeN _ _ _) (by rfl)))

theorem wf_loadExp (j : Fin 42) (o : Option ℕ) : (loadExp C j o).WF := by
  cases o with
  | none => exact NumberKit.wf_emitW _ _
  | some _ => exact ⟨trivial, NumberKit.wf_dropN _ _, wf_unframeN _ _ _, trivial⟩

theorem count_loadExp (j : Fin 42) (o : Option ℕ) :
    pcount (loadExp C j o) ≤ o.getD 0 + 3*W C + 4 := by
  cases o <;> simp [loadExp, pcount, DHM.pcount_emitW, DHM.pcount_dropN, pcount_unframeN, ex,
    length_toBits] <;> omega

/-- Slots 10, 11, 12 hold the multiplier, addend and second factor. -/
def keyPowerSetup (a b c : Option ℕ) : Prog 42 :=
  setupC C.P ⨾ loadExp C 10 a ⨾ loadExp C 11 b ⨾ loadExp C 12 c

/-- Compute the affine exponent in slot 14 and exponentiate the generator into slot 15. -/
def uKeyPow : Fin 28 → Fin 42 :=
  ![15, 6, 14, 5, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 37, 38, 39, 40, 41]

def keyPowerCore : Prog 42 := coreP2 ⨾ map uKeyPow ModArith.powModP

def keyPowerPost : Prog 42 := .prim (.copy 1 0) ⨾ outG 1 15 C.P.width

def powerA (a b c : Option ℕ) : ℕ :=
  7*C.P.width + 9*W C + a.getD 0 + b.getD 0 + c.getD 0 + 27

theorem powerShape (a b c : Option ℕ) :
    ShapeX 0 (keyPowerSetup C a b c) keyPowerCore (keyPowerPost C)
      (powerA C a b c) (3*C.P.width+4) where
  lf_setup := ⟨lf_setupC _, lf_loadExp _ _ _, lf_loadExp _ _ _, lf_loadExp _ _ _⟩
  wf_setup := ⟨wf_setupC _, wf_loadExp _ _ _, wf_loadExp _ _ _, wf_loadExp _ _ _⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq (cf_loadExp _ _ _) (cf_seq (cf_loadExp _ _ _) (cf_loadExp _ _ _)))
  ng_core := rfl
  wf_core := ⟨⟨WF.map uM2_inj ModArith.wf_mulModP, WF.map uS2_inj ModArith.wf_addModP⟩,
      WF.map (show Function.Injective uKeyPow by decide) ModArith.wf_powModP⟩
  tbC_core := by simp only [keyPowerCore, coreP2, tbC, Prog.tbC_map, ModArith.tbC_mulModP,
    ModArith.tbC_powModP]; decide
  tbD_core := by simp only [keyPowerCore, coreP2, tbD, Prog.tbD_map, ModArith.tbD_mulModP,
    ModArith.tbD_powModP]; decide
  lf_post := ⟨trivial, lf_outG _ _ _⟩
  wf_post := ⟨trivial, wf_outG _ _ _⟩
  cf_post := cf_seq (by rfl) (cf_outG _ _ _)
  pc_pre := by
    have := count_loadExp C 10 a
    have := count_loadExp C 11 b
    have := count_loadExp C 12 c
    simp only [keyPowerSetup, pcount, pcount_setupC, powerA]
    omega
  pc_post := by simp [keyPowerPost, pcount, pcount_outG]; omega

noncomputable def keyPowerM (a b c : Option ℕ) : Machine :=
  machB 0 (keyPowerSetup C a b c) keyPowerCore (keyPowerPost C) (nn C)

theorem cost_keyPowerM (t : ℕ) (a b c : Option ℕ) (ha : a.getD 0 ≤ nn C)
    (hb : b.getD 0 ≤ nn C) (hc : c.getD 0 ≤ nn C) :
    (keyPowerM C a b c).cost ≤ KMX * X C t ^ 4 := by
  have hw : C.P.width ≤ X C t := by unfold X; omega
  have hn := nn_le C t
  have h1 := one_le_X C t
  apply machCostX (powerShape C a b c)
  · simp only [keyPowerCore, coreP2, Prog.size, Prog.size_map, (ModArith.bounds_mulModP 0).2.2,
      (ModArith.bounds_addModP 0).2.2, (ModArith.bounds_powModP 0).2.2]; decide
  · exact h1
  · unfold powerA W DHImpl.W; omega
  · omega
  · omega

theorem val_ex (hv : C.P.Valid) {v : ℕ} (hvq : v < C.P.q) : val (ex C v) = v :=
  ModArith.toBits_lt_val (lt_trans hvq (q_lt_W hv))

theorem powerOutput (hv : C.P.Valid) (s : Store 42) (hB : Blank19 s) (hC : Consts C.P s)
    {a b c : ℕ} (ha : a < C.P.q) (hb : b < C.P.q) (hc : c < C.P.q)
    (h10 : s 10 = ex C a) (h11 : s 11 = ex C b) (h12 : s 12 = ex C c) :
    run (keyPowerPost C) (run keyPowerCore s) 1 =
      s 0 ++ MultiTapeTM.frame (C.P.elt ((b + a*c) % C.P.q)) := by
  have hq := hv.2.1.pos
  rw [keyPowerCore, coreP2, run_seq, run_seq,
    run_mulq hv uM2_inj uM2_sc rfl s hB hC
      (by change (s 10).length = _; rw [h10]; exact length_toBits _ _)
      (by change val (s 10) < _; rwa [h10, val_ex C hv ha])]
  change run (keyPowerPost C) (run (map uKeyPow ModArith.powModP)
    (run (map uS2 ModArith.addModP)
      (Function.update s 13 (ex C (val (s 10) * val (s 12) % C.P.q))))) 1 = _
  rw [h10, h12, val_ex C hv ha, val_ex C hv hc]
  let s1 := Function.update s (13 : Fin 42) (ex C (a*c % C.P.q))
  have hB1 : Blank19 s1 := hB.update (by decide) _
  have hC1 : Consts C.P s1 := hC.update (by decide) _
  have e13 : s1 13 = ex C (a*c % C.P.q) := by simp [s1]
  have e11 : s1 11 = ex C b := by simp [s1, h11]
  change run (keyPowerPost C) (run _ (run _ s1)) 1 = _
  rw [run_addq hv uS2_inj uS2_sc rfl s1 hB1 hC1
    (by change (s1 11).length = _; rw [e11]; exact length_toBits _ _)
    (by change (s1 13).length = _; rw [e13]; exact length_toBits _ _)
    (by change val (s1 11) < _; rwa [e11, val_ex C hv hb])
    (by change val (s1 13) < _; rw [e13, val_ex C hv (Nat.mod_lt _ hq)]; exact Nat.mod_lt _ hq)]
  change run (keyPowerPost C) (run _ (Function.update s1 14
    (ex C ((val (s1 11) + val (s1 13)) % C.P.q)))) 1 = _
  rw [e11, e13, val_ex C hv hb, val_ex C hv (Nat.mod_lt _ hq), Nat.add_mod_mod]
  let e := (b + a*c) % C.P.q
  let s2 := Function.update s1 (14 : Fin 42) (ex C e)
  have hB2 : Blank19 s2 := hB1.update (by decide) _
  have hC2 : Consts C.P s2 := hC1.update (by decide) _
  have e14 : s2 14 = ex C e := by simp [s2]
  change run (keyPowerPost C) (run _ s2) 1 = _
  rw [run_pow (u := uKeyPow) (by decide) (by decide) s2 hB2 C.P.p
    (by change val (s2 5) = _; rw [hC2.h5, DHImpl.val_Mw hv])
    (by change (s2 5).length = _; rw [hC2.h5]; simp) (DHImpl.two_p_le hv)
    (by change (s2 6).length = _; rw [hC2.h6]; simp)
    (by change (s2 4).length = _; rw [hC2.h4]; simp)
    (by change val (s2 6) < _; rw [hC2.h6, DHImpl.val_Gw hv]; exact Nat.mod_lt _ (p_pos hv))
    (by change val (s2 4) < _; rw [hC2.h4, DHImpl.val_ONEw hv]; exact hv.1.one_lt)]
  change run (keyPowerPost C) (Function.update s2 15 (toBits (W C)
    (val (s2 4) * val (s2 6) ^ val (s2 14) % C.P.p))) 1 = _
  rw [hC2.h4, hC2.h6, e14, DHImpl.val_ONEw hv, DHImpl.val_Gw hv,
    val_ex C hv (show e < C.P.q from Nat.mod_lt _ hq), one_mul, ← Nat.pow_mod]
  rw [keyPowerPost, run_seq, run_prim]
  simp only [Prim.apply]
  rw [run_outG (by decide) _ _ (by simp [DHImpl.W, length_toBits])]
  simp [s2, s1, DHImpl.take_W, elt_eq_toBits, e]

theorem run_keyPowerM (hv : C.P.Valid) {a b c : ℕ} (ha : a < C.P.q) (hb : b < C.P.q)
    (hc : c < C.P.q) {oa ob oc : Option ℕ} (x : List Bool) (hx : x.length ≤ nn C)
    (fa : FieldAt C x oa a) (fb : FieldAt C x ob b) (fc : FieldAt C x oc c) :
    (keyPowerM C oa ob oc).run x = PMF.pure (x ++ MultiTapeTM.frame (C.P.elt ((b+a*c)%C.P.q))) := by
  rw [keyPowerM, run_machBX_zero_of_le (powerShape C oa ob oc) _ _ hx]
  let s := run (setupC C.P) (Function.update (inputStore 0 x) 2 [])
  have hs : Init C.P s x [] := init_setupC _ _ _
  rw [keyPowerSetup, run_seq, run_seq, run_seq]
  change PMF.pure (run _ (run _ (run _ (run _ (run _ s)))) 1) = _
  rw [run_loadExp C (by decide) s (hs.blank 10 (by decide)) (hs.blank 18 (by decide)) (hs.t0.symm ▸ fa)]
  let sa := Function.update s (10 : Fin 42) (ex C a)
  change PMF.pure (run _ (run _ (run _ (run _ sa))) 1) = _
  rw [run_loadExp C (by decide) sa (by simp [sa, hs.blank 11 (by decide)])
    (by simp [sa, hs.blank 18 (by decide)]) (by simpa [sa, hs.t0] using fb)]
  let sb := Function.update sa (11 : Fin 42) (ex C b)
  change PMF.pure (run _ (run _ (run _ sb)) 1) = _
  rw [run_loadExp C (by decide) sb (by simp [sb, sa, hs.blank 12 (by decide)])
    (by simp [sb, sa, hs.blank 18 (by decide)]) (by simpa [sb, sa, hs.t0] using fc)]
  let sc := Function.update sb (12 : Fin 42) (ex C c)
  have hB : Blank19 sc := ((hs.blank19.update (by decide) _).update (by decide) _).update (by decide) _
  have hC : Consts C.P sc := ((hs.consts.update (by decide) _).update (by decide) _).update (by decide) _
  change PMF.pure (run _ (run _ sc) 1) = _
  rw [powerOutput C hv sc hB hC ha hb hc (by simp [sc, sb, sa]) (by simp [sc, sb]) (by simp [sc])]
  simp [sc, sb, sa, hs.t0]

end Foundations.CSM
