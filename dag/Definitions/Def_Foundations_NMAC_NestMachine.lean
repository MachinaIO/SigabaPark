import Definitions.Def_Foundations_NMAC_Tape
import Definitions.Def_Foundations_Cascade_Cost

/-! # The two keyed cascade calls of NMAC and the two-key nest

The outer key travels across the inner cascade through a carry-along phase.
A second cascade hashes the padded inner digest. The uniform bound includes
both variable-length clocks and both copies of the base machine. -/

set_option maxHeartbeats 2000000

namespace Foundations.NMAC.Tape

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL
open Foundations.Cascade.Tape Foundations.HashSignU

def runC (b : Bool) (iv : List Bool) (F : List Bool → List Bool → List Bool)
    (k : List Bool) (xs : List (List Bool)) : List Bool :=
  NMAC.cascade F (keyW b iv k) (blocksW b k xs)

def nestedFun (b : Bool) (iv pad : List Bool) (w : ℕ) (F : List Bool → List Bool → List Bool)
    (k : List Bool) (xs : List (List Bool)) : List Bool :=
  runC b iv F (k.drop w) [runC b iv F (k.take w) xs ++ pad]

def lim (Z : ℕ) := 100*(Z+1)^2

noncomputable def subM (pw : List Bool) (κ n ell : ℕ) (M : Machine) : Machine :=
  machine pw (bound pw [] κ n ell) ell M

noncomputable def bothM (b : Bool) (pw iv pad : List Bool) (κ n ell w Z : ℕ) (M : Machine) : Machine :=
  (Carry.carry (preM b iv w (lim Z)) (subM pw κ n (ell+1) M) (postM b iv pad (lim Z)) (lim Z)).andThenLin
    (subM pw κ n 2 M)

theorem det_bothM (b : Bool) (pw iv pad : List Bool) (κ n ell w Z : ℕ) (M : Machine) (hd : M.Deterministic) :
    (bothM b pw iv pad κ n ell w Z M).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_carry _ _ _ _
    (det_preM b iv w _) (det_machine _ _ _ M hd) (det_postM b iv pad _)) (det_machine _ _ _ M hd)

private theorem call_len (b : Bool) (iv k : List Bool) (xs : List (List Bool)) :
    (call b iv k xs).length ≤ 2*iv.length+6*k.length+2*(encodeTuple xs).length+5 := by
  cases b <;> simp [call, keyW, blocksW, PRFMAC.length_three, Prog.encodeTuple_cons,
    Prog.length_frame, Prog.encodeTuple_nil] <;> omega

private theorem run_sub (b : Bool) (pw iv k : List Bool) (xs : List (List Bool))
    (κ n ell w : ℕ) (M : Machine) (F : List Bool → List Bool → List Bool)
    (hw : k.length = w) (hi : (if b then iv.length else w) = κ) (hb : b = true → w = n)
    (he : xs.length+1 ≤ ell) (hl : ∀ a ∈ xs, a.length = n)
    (hf : ∀ t a, t.length = κ → a.length = n → (F t a).length = κ)
    (hr : ∀ t a, t.length = κ → a.length = n → ∀ r ∈ (M.run (encodeTuple [pw,t,a])).support,
      r = MultiTapeTM.frame (F t a)) :
    (subM pw κ n ell M).run (call b iv k xs) = PMF.pure (MultiTapeTM.frame (runC b iv F k xs)) ∧
      (runC b iv F k xs).length = κ := by
  have hk : (keyW b iv k).length = κ := by cases b <;> simp_all [keyW]
  have hx : (blocksW b k xs).length ≤ ell := by cases b <;> simp_all [blocksW] <;> omega
  have hx' : ∀ a ∈ blocksW b k xs, a.length = n := by
    cases b <;> simp_all [blocksW]
  exact ⟨run_machine pw [] κ n ell M F hf hr _ _ hk hx hx', NMAC.length_cascade F κ n hf _ _ hk hx'⟩

theorem run_bothM (b : Bool) (pw tag iv pad k : List Bool) (κ n ell w Z : ℕ) (M : Machine)
    (F : List Bool → List Bool → List Bool) (xs : List (List Bool))
    (hk : k.length = w+w) (hi : (if b then iv.length else w) = κ) (hb : b = true → w = n)
    (hp : κ+pad.length=n) (he : xs.length ≤ ell) (hl : ∀ a ∈ xs, a.length = n)
    (zt : tag.length ≤ Z) (zi : iv.length ≤ Z) (zw : w ≤ Z) (zn : n ≤ Z) (ze : ell ≤ Z)
    (hf : ∀ t a, t.length = κ → a.length = n → (F t a).length = κ)
    (hr : ∀ t a, t.length = κ → a.length = n → ∀ r ∈ (M.run (encodeTuple [pw,t,a])).support,
      r = MultiTapeTM.frame (F t a)) :
    (bothM b pw iv pad κ n ell w Z M).run (encodeTuple [tag,k,encodeTuple xs]) =
      PMF.pure (MultiTapeTM.frame (nestedFun b iv pad w F k xs)) := by
  have h1 : (k.take w).length = w := by simp [hk]
  have h2 : (k.drop w).length = w := by simp [hk]
  have hm : (encodeTuple xs).length ≤ Z*(2*Z+1) := by
    rw [Glue.length_encodeTuple_eq xs n hl]
    exact Nat.mul_le_mul (he.trans ze) (by omega)
  have hcall := call_len b iv (k.take w) xs
  let t := runC b iv F (k.take w) xs
  obtain ⟨hc,ht⟩ := run_sub b pw iv (k.take w) xs κ n (ell+1) w M F h1 hi hb (by omega) hl hf hr
  change t.length = κ at ht
  have htp : (t++pad).length = n := by simp [ht,hp]
  have houter := (run_sub b pw iv (k.drop w) [t++pad] κ n 2 w M F h2 hi hb (by simp)
    (by simpa using htp) hf hr).1
  have hpre := run_preM b iv tag k xs w (lim Z)
    (by rw [PRFMAC.length_three, lim]; nlinarith)
    (by unfold lim; nlinarith) (by rw [List.length_append, Prog.length_frame, lim]; nlinarith)
    (by unfold lim; nlinarith)
  have hcarry : (encodeTuple [call b iv (k.take w) xs,k.drop w]).length ≤ lim Z := by
    rw [PRFMAC.length_two, lim]; nlinarith
  have hpost := run_postM b iv pad (k.drop w) t (lim Z)
    (by rw [PRFMAC.length_two, Prog.length_frame, lim]; nlinarith)
    (by unfold lim; nlinarith) (by unfold lim; nlinarith)
    (by rw [List.length_append, Prog.encodeTuple_single, Prog.length_frame, Prog.length_frame, lim]; nlinarith)
  rw [bothM, Machine.run_andThenLin, Carry.run_carry_tuple _ _ _ _ _ _ _ hpre hcarry,
    hc, PMF.pure_bind, hpost, PMF.pure_bind]
  exact houter

theorem cost_both_uniform : ∃ C e : ℕ, ∀ b (pw iv pad : List Bool) κ n ell w Z (M : Machine),
    1 ≤ Z → pw.length ≤ Z → iv.length ≤ Z → pad.length ≤ Z → κ ≤ Z → n ≤ Z →
    ell ≤ Z → w ≤ Z → M.cost ≤ Z → (bothM b pw iv pad κ n ell w Z M).cost ≤ C*Z^e := by
  obtain ⟨A,d,hA⟩ := cost_machine_uniform
  apply Exists.intro; apply Exists.intro
  intro b pw iv pad κ n ell w Z M hZ hpw hi hp hκ hn he hw hM
  have hZL : Z+2 ≤ lim Z := by unfold lim; nlinarith
  have hB (j : ℕ) (hj : j ≤ Z+2) : bound pw [] κ n j ≤ lim Z := by
    have := Nat.mul_le_mul hj (show 2*n+1 ≤ 2*Z+1 by omega)
    simp [bound,lim]; nlinarith
  have hsub (j : ℕ) (hj : j ≤ Z+2) : (subM pw κ n j M).cost ≤ A*(lim Z)^d :=
    hA _ _ _ M _ (by omega) (by omega) (hB _ hj) (by omega) (by omega)
  apply (Machine.cost_andThenLin_le_mul (Carry.carry _ _ _ _) _).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_carry_le _ _ _ _)) (hsub 2 (by omega))).trans
  unfold Carry.carryFactor Carry.onFirstFactor
  have h1 := (cost_preM b iv w (lim Z))
  have h2 := (cost_postM b iv pad (lim Z))
  have h3 := hsub (ell+1) (by omega)
  have v1 := hi.trans (pv (Z := Z))
  have v2 := hp.trans (pv (Z := Z))
  have v3 := hw.trans (pv (Z := Z))
  have vL : lim Z ≤ (100*(1+1)^2)*Z^(1*2) := by
    unfold lim
    calc 100*(Z+1)^2 ≤ 100*((1+1)*Z)^2 := by gcongr <;> omega
         _ = _ := by ring
  have pre := h1.trans (pb_mul (pc _) (pb_pow 2 (pb_add hZ (pb_add hZ
    (pb_add hZ (pb_mul (pc _) vL) (pb_mul (pc _) v1)) (pb_mul (pc _) v3)) (pc _))))
  have post := h2.trans (pb_mul (pc _) (pb_pow 2 (pb_add hZ (pb_add hZ
    (pb_add hZ (pb_mul (pc _) vL) (pb_mul (pc _) v1)) v2) (pc _))))
  have inner := h3.trans (pb_mul (pc _) (pb_pow d vL))
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

end Foundations.NMAC.Tape
