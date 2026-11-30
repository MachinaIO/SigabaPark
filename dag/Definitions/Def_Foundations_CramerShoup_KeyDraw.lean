import Definitions.Def_Foundations_CramerShoup_MBase

/-!
# Drawing Cramer–Shoup key material

A bounded stage appends a fresh exponent to a growing tuple. The exponent uses
the same fixed-width representation as the secret key. Its reduction modulo
the subgroup order is an explicit modular multiplication on the tapes.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM Foundations.DHM SchnorrImpl

variable (C : CramerShoup.Comp)

def drawPost : Prog 42 := .prim (.copy 1 0) ⨾ outG 1 10 (W C)

def drawCore : Prog 42 := map uZ ModArith.mulModP

theorem drawShape (t : ℕ) : ShapeX t (setupC C.P) drawCore (drawPost C)
    (3*t + 7*C.P.width + 15) (3*(W C) + 4) where
  lf_setup := lf_setupC _
  cf_setup := cf_setupC _
  wf_setup := wf_setupC _
  ng_core := rfl
  wf_core := WF.map uZ_inj ModArith.wf_mulModP
  tbC_core := by simp only [drawCore, Prog.tbC_map, ModArith.tbC_mulModP]; decide
  tbD_core := by simp only [drawCore, Prog.tbD_map, ModArith.tbD_mulModP]; decide
  lf_post := ⟨trivial, lf_outG _ _ _⟩
  cf_post := by simpa only [drawPost, Prog.CoinFree, coinFreeB, Bool.true_and] using cf_outG (1 : Fin 42) 10 (W C)
  wf_post := ⟨trivial, wf_outG _ _ _⟩
  pc_pre := by rw [pcount_setupC]; omega
  pc_post := by simp [drawPost, pcount, pcount_outG]; omega

noncomputable def drawM (t : ℕ) : Machine :=
  machB t (setupC C.P) drawCore (drawPost C) (nn C)

theorem run_drawM (hv : C.P.Valid) (t : ℕ) (x : List Bool) (hx : x.length ≤ nn C) :
    (drawM C t).run x = (NumberKit.expSampler C.P.q t).map
      (fun a => x ++ MultiTapeTM.frame (ex C a)) := by
  rw [drawM, run_machBX (drawShape C t), List.take_of_length_le (by omega),
    ← DHImpl.map_coins t C.P.q]
  congr 1
  funext u
  let s := run (setupC C.P) (Function.update (inputStore 0 x) 2 u)
  have hs : Init C.P s x u := init_setupC C.P x u
  have hr : run drawCore s = Function.update s 10 (ex C (val u % C.P.q)) := by
    rw [drawCore, run_mulq hv uZ_inj uZ_sc rfl s hs.blank19 hs.consts
      (by change (s 4).length = _; rw [hs.consts.h4]; simp)
      (by change val (s 4) < _; rw [hs.consts.h4, DHImpl.val_ONEw hv]; exact hv.2.1.one_lt)]
    change Function.update s 10 (toBits _ (val (s 4) * val (s 2) % _)) = _
    rw [hs.consts.h4, hs.t2, DHImpl.val_ONEw hv, one_mul]
    rfl
  change run (drawPost C) (run drawCore s) 1 = _
  rw [hr, drawPost, run_seq, run_prim]
  simp only [Prim.apply]
  rw [run_outG (by decide) _ _ (by simp [ex, length_toBits])]
  simp [hs.t0, ex, List.take_of_length_le (show (toBits (W C) (val u % C.P.q)).length ≤ W C from (length_toBits _ _).le)]

theorem cost_drawM (t : ℕ) : (drawM C t).cost ≤ KMX * X C t ^ 4 := by
  apply machCostX (drawShape C t)
  · have h := size_coreP1
    change (map uZ ModArith.mulModP).size + (map uA1 ModArith.powModP).size ≤ _ at h
    unfold drawCore
    omega
  · exact one_le_X C t
  · have := t_le_X C t
    have := one_le_X C t
    have : C.P.width ≤ X C t := by unfold X; omega
    omega
  · have := one_le_X C t
    have : C.P.width ≤ X C t := by unfold X; omega
    unfold W DHImpl.W
    omega
  · have := nn_le C t; omega

/-- Initialize the sampling tape with the raw hash key. -/
noncomputable def hashKeyM : Machine :=
  machB C.pH.keyLen (.nop 3) (.nop 3) (.prim (.copy 1 2)) 0

theorem hashKeyShape (l : ℕ) : ShapeX l (.nop 3) (.nop 3) (.prim (.copy 1 2))
    (3*l+2) 1 where
  lf_setup := trivial
  cf_setup := rfl
  wf_setup := trivial
  ng_core := rfl
  wf_core := trivial
  tbC_core := by decide
  tbD_core := by decide
  lf_post := trivial
  cf_post := rfl
  wf_post := trivial
  pc_pre := by simp [Prog.nop, pcount]
  pc_post := by decide

theorem run_hashKeyM (x : List Bool) : (hashKeyM C).run x = uniformWord C.pH.keyLen := by
  rw [hashKeyM, run_machBX (hashKeyShape _)]
  simp [run_nop, run_prim, Prim.apply, uniformWord]
  exact PMF.map_id _

theorem cost_hashKeyM (t : ℕ) : (hashKeyM C).cost ≤ KMX * X C t ^ 4 := by
  apply machCostX (hashKeyShape _)
  · decide
  · exact one_le_X C t
  · have := one_le_X C t
    have : C.pH.keyLen ≤ X C t := by unfold X; omega
    omega
  · have := one_le_X C t; omega
  · omega

/-- Starting with the hash key, append n independently sampled exponent words. -/
noncomputable def keyDraws (t : ℕ) : ℕ → Machine
  | 0 => hashKeyM C
  | n+1 => (keyDraws t n).andThenLin (drawM C t)

/-- The corresponding distribution on the intermediate tape. -/
noncomputable def keyTapeLaw (t : ℕ) : ℕ → PMF (List Bool)
  | 0 => uniformWord C.pH.keyLen
  | n+1 => (keyTapeLaw t n).bind fun x => (NumberKit.expSampler C.P.q t).map fun a =>
      x ++ MultiTapeTM.frame (ex C a)

theorem keyTapeLaw_length (t n : ℕ) {x : List Bool} (hx : x ∈ (keyTapeLaw C t n).support) :
    x.length = C.pH.keyLen + n * (2 * W C + 1) := by
  induction n generalizing x with
  | zero => simpa using BitString.length_of_mem_support_uniformList (n := C.pH.keyLen) hx
  | succ n ih =>
    obtain ⟨y, hy, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    rw [PMF.support_map, Set.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    simp [ih hy, Prog.length_frame, ex, length_toBits, Nat.succ_mul]
    <;> omega

theorem run_keyDraws (hv : C.P.Valid) (t n : ℕ) (hn : n ≤ 7) (x : List Bool) :
    (keyDraws C t n).run x = keyTapeLaw C t n := by
  induction n with
  | zero => exact run_hashKeyM C x
  | succ n ih =>
    rw [keyDraws, Machine.run_andThenLin, ih (by omega), keyTapeLaw]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro y hy
    apply run_drawM C hv
    have h := keyTapeLaw_length C t n hy
    have hw := width_le_Sz C
    have hk : C.pH.keyLen ≤ Sz C := by unfold Sz; omega
    have hmul := Nat.mul_le_mul_right (2 * W C + 1) (show n ≤ 7 by omega)
    unfold W DHImpl.W at *
    unfold nn Nb
    omega

theorem cost_keyDraws (t n : ℕ) :
    (keyDraws C t n).cost ≤ (500000*KMX) ^ n * KMX * X C t ^ (4*(n+1)) := by
  induction n with
  | zero => simpa [keyDraws] using cost_hashKeyM C t
  | succ n ih =>
    calc
      _ ≤ 500000 * (keyDraws C t n).cost * (drawM C t).cost :=
        Machine.cost_andThenLin_le_mul _ _
      _ ≤ 500000 * ((500000*KMX)^n * KMX * X C t ^ (4*(n+1))) * (KMX * X C t ^ 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ih) (cost_drawM C t)
      _ = _ := by rw [show 4*(n+1+1) = 4*(n+1)+4 by omega, pow_add, pow_succ (500000*KMX)]; ring

/-- Layout of the seven reduced exponents after the raw hash key. -/
def keyMaterial (a : ℕ) (r : CramerShoup.Rest) : List Bool :=
  r.s ++ encodeTuple [ex C a, ex C r.σ, ex C r.τ, ex C r.σ₁, ex C r.τ₁, ex C r.σ₂, ex C r.τ₂]

theorem keyTapeLaw_seven (t : ℕ) : keyTapeLaw C t 7 =
    (NumberKit.expSampler C.P.q t).bind fun a =>
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map (keyMaterial C a) := by
  simp only [keyTapeLaw, CramerShoup.restLaw, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.bind_map, keyMaterial, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_nil,
    List.append_assoc]
  rw [PMF.bind_comm (uniformWord C.pH.keyLen) (NumberKit.expSampler C.P.q t)]
  simp only [PMF.bind_map, PMF.bind_bind, List.append_assoc, ← PMF.bind_pure_comp, Function.comp_def, PMF.pure_bind]

/-- The complete joint sampling law for key generation. -/
theorem run_keyMaterial (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    (keyDraws C t 7).run x = (NumberKit.expSampler C.P.q t).bind fun a =>
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map (keyMaterial C a) :=
  (run_keyDraws C hv t 7 (by decide) x).trans (keyTapeLaw_seven C t)

end Foundations.CSM
