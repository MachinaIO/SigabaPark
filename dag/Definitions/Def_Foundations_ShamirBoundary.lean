import Definitions.Def_Foundations_ShamirRoot
/-! # Boundary cases of Shamir extraction (Theorem 10.6)
Normalize signed unit exponents with |e| ≤ 1 to exponent 2^W−1 and auxiliary
exponent 1. The unique W-bit inverse coefficient is then 1. For modulus one,
carry a one-bit flag selecting its canonical residue zero at the output.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Foundations.ShamirBoundary
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM ShamirRoutes
open ShamirRoot (Stage seq first followed carried)

def pre (L W : ℕ) : Prog 42 :=
  putW 8 (toBits L 1) ⨾ putW 9 (toBits W 0) ⨾ putW 10 (toBits W 1) ⨾
  putW 11 (toBits L 3) ⨾ putW 12 (toBits W (2^W-1)) ⨾
  .prim (.eq 1 8 13) ⨾ .prim (.eq 2 9 14) ⨾ .prim (.eq 2 10 15) ⨾
  .ifBit 13 (.prim (.copy 1 11) ⨾ .prim (.copy 4 8) ⨾ .prim (.copy 5 8)) (.nop 1) ⨾
  .ifBit 14 (.prim (.copy 16 14)) (.prim (.copy 16 15)) ⨾
  .ifBit 16 (.prim (.copy 2 12) ⨾ .prim (.copy 3 10) ⨾ .prim (.copy 4 5) ⨾
    .prim (.clear 6) ⨾ .ifBit 7 (.prim (.snoc 6 false)) (.prim (.snoc 6 true))) (.nop 1) ⨾
  frmL 20 (budget L W) [1,2,3,4,5,6,7] ⨾ frmL 41 (budget L W) [20,13]

def regs : List (Fin 42) := [1,2,3,4,5,6,7]

theorem flags (L W : ℕ) : (pre L W).LoopFree ∧ (pre L W).CoinFree := by
  have la := lf_frmL (20 : Fin 42) (budget L W) [1,2,3,4,5,6,7]
  have lb := lf_frmL (41 : Fin 42) (budget L W) [20,13]
  have ca := cf_frmL (20 : Fin 42) (budget L W) [1,2,3,4,5,6,7]
  have cb := cf_frmL (41 : Fin 42) (budget L W) [20,13]
  constructor
  · simp only [pre,Prog.LoopFree,Prog.nop,loopFree_putW,la,lb,and_self]
  · simp only [CoinFree] at ca cb ⊢
    have lit (o : Fin 42) (v : List Bool) : (putW o v).coinFreeB = true := coinFree_putW ..
    simp [pre,coinFreeB,Prog.nop,ca,cb,lit]

noncomputable def prepare (L W : ℕ) := parseM regs (pre L W) (budget L W) (budget L W)

def words (L W n e f w y : ℕ) (sf se : Bool) :=
  let small := e = 0 ∨ e = 1
  let z := n = 1
  encodeTuple [encodeTuple [toBits L (if z then 3 else n),toBits W (if small then 2^W-1 else e),
    toBits W (if small then 1 else f),toBits L (if z then 1 else if small then y else w),
    toBits L (if z then 1 else y),[if small then !se else sf],[se]],[decide z]]

private theorem bits_eq (W x y : ℕ) (hx : x < 2^W) (hy : y < 2^W) :
    toBits W x = toBits W y ↔ x = y := by
  constructor
  · intro h; simpa only [RSATDF.InvModP.toBits_lt hx,RSATDF.InvModP.toBits_lt hy] using congrArg val h
  · rintro rfl; rfl

theorem prepare_run (L W n e f w y : ℕ) (sf se : Bool) (hn : n < 2^L) (he : e < 2^W)
    (h1 : 1 < 2^W) (hn1 : 1 < 2^L) :
    (prepare L W).run (encodeTuple [toBits L n,toBits W e,toBits W f,toBits L w,toBits L y,[sf],[se]]) =
      PMF.pure (words L W n e f w y sf se) := by
  let N := budget L W
  let a := [toBits L n,toBits W e,toBits W f,toBits L w,toBits L y,[sf],[se]]
  rw [prepare,run_parseM regs (by unfold regs Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ a rfl
    (by simp [a,budget];omega) (by simp [a,budget,encodeTuple_cons,encodeTuple_nil];omega)]
  apply congrArg PMF.pure
  have hnB := bits_eq L n 1 hn hn1
  have heB := bits_eq W e 1 he h1
  have hzB := bits_eq W e 0 he (Nat.two_pow_pos W)
  simp only [pre,run_seq,run_putW,run_prim,Prim.apply,run_ifBit,run_nop]
  simp (config := {decide := true}) only [ld,updApp,regs,a,Function.update_self,
    Function.update_of_ne,ne_eq,not_false_eq_true,List.nil_append,hd_cons,hnB,heB,hzB,decide_eq_true_eq]
  by_cases z : n=1 <;> by_cases k : e=0 <;> by_cases j : e=1 <;> cases se <;>
    simp (config := {decide := true}) [z,k,j,words,Function.update_apply,hd] at * <;>
    rw [run_frmL_full 20 _ [1,2,3,4,5,6,7] _ (by decide) (by decide) (by
      simp (config := {decide := true}) [Function.update_apply,budget];omega)] <;>
    rw [run_frmL 41 _ [20,13] _ (by decide) (by decide) (by
      simp (config := {decide := true}) [clrL,Function.update_apply,budget,encodeTuple_cons,encodeTuple_nil];omega)] <;>
    simp (config := {decide := true}) [clrL,Function.update_apply,k,j,z]

def post (L : ℕ) : Prog 42 := .ifBit 2 (putW 41 (encodeTuple [toBits L 0])) (.prim (.copy 41 1))

noncomputable def select (L W : ℕ) := parseM [1,2] (post L) (budget L W) (budget L W)

theorem select_run (L W x : ℕ) (z : Bool) : (select L W).run
    (encodeTuple [encodeTuple [toBits L x],[z]]) = PMF.pure (encodeTuple [toBits L (if z then 0 else x)]) := by
  have lf : (post L).LoopFree := ⟨loopFree_putW ..,trivial⟩
  have cf : (post L).CoinFree := by
    have h := coinFree_putW (41 : Fin 42) (encodeTuple [toBits L 0])
    simpa only [post,CoinFree,coinFreeB,Bool.and_true] using h
  rw [select,run_parseM _ (by unfold Reserved;decide) _ lf cf _ _ _ rfl
    (by simp [budget,encodeTuple_cons,encodeTuple_nil]; omega)
    (by simp [budget,encodeTuple_cons,encodeTuple_nil]; omega)]
  cases z <;> simp [post,run_ifBit,hd,run_putW,run_prim,Prim.apply,ld,updApp]

def preCost (L W : ℕ) := KM*(180*budget L W+180)^2
def postCost (L W : ℕ) := KM*(30*budget L W+30)^2

theorem pre_cost (L W : ℕ) : (prepare L W).cost ≤ preCost L W := by
  apply (cost_parseM_le regs (flags L W).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [pre,pcount,pcount_putW,pcount_frmL,regs,Prog.nop,budget];omega

theorem post_cost (L W : ℕ) : (select L W).cost ≤ postCost L W := by
  apply (cost_parseM_le [1,2] (Q := post L) ⟨loopFree_putW ..,trivial⟩ _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [post,pcount,pcount_putW,encodeTuple_cons,encodeTuple_nil,budget];omega

noncomputable def algorithm (L W : ℕ) : Stage :=
  seq ⟨prepare L W,preCost L W,pre_cost L W⟩
    (seq (first (budget L W) (ShamirRoot.algorithm L W)) ⟨select L W,postCost L W,post_cost L W⟩)

private theorem simple (L W n : ℕ) [NeZero n] (w : (ZMod n)ˣ) (se : Bool)
    (hn : 1 < n) (hL : n < 2^L) (hW : 2 ≤ W) :
    (ShamirRoot.algorithm L W).M.run
      (ShamirRoot.request L W n (2^W-1) 1 w w (!se) se) =
      PMF.pure (encodeTuple [toBits L ((ShamirRoot.signedUnit (!se) w : (ZMod n)ˣ) : ZMod n).val]) := by
  have h4 : 4 ≤ (2:ℕ)^W := Nat.pow_le_pow_right (n := 2) (by decide) hW
  obtain ⟨t,q,ht,hrel,hr⟩ := ShamirRoot.computation L W n (2^W-1) 1 w w (!se) se hn hL
    (by omega) (by omega) (by omega) (Nat.coprime_one_left _)
  have hq : q = 0 := by
    by_contra h
    have hh : 2^W-1 ≤ (2^W-1)*q := by
      simpa using Nat.mul_le_mul_left (2^W-1) (show 1 ≤ q by omega)
    simp only [one_mul] at hrel;omega
  subst q
  simp at hrel
  simpa [hrel] using hr

private theorem trivialExponent {n : ℕ} (e f : ℤ) (w y : (ZMod n)ˣ)
    (hs : e.natAbs ≤ 1) (hc : f.natAbs.Coprime e.natAbs) (hw : w^e = y^f) :
    (ShamirRoot.signedUnit (!(decide (0 ≤ e))) y)^e = y := by
  have he : e = 0 ∨ e = 1 ∨ e = -1 := by
    cases e with
    | ofNat n => change n ≤ 1 at hs; interval_cases n <;> decide
    | negSucc n =>
      change n+1 ≤ 1 at hs
      have hh : n = 0 := by omega
      subst n;decide
  rcases he with rfl | rfl | rfl
  · have hf : f.natAbs = 1 := by simpa using hc
    have h : f = 1 ∨ f = -1 := by
      cases f with
      | ofNat n => change n = 1 at hf;subst n;decide
      | negSucc n =>
        change n+1 = 1 at hf
        have hh : n=0 := by omega
        subst n;decide
    rcases h with rfl | rfl <;> simp at hw ⊢ <;> first | exact hw | exact hw.symm
  · simp [ShamirRoot.signedUnit]
  · simp [ShamirRoot.signedUnit]

theorem complete (L W n : ℕ) [NeZero n] (e f : ℤ) (w y : (ZMod n)ˣ)
    (hLW : 2 ≤ L) (hWW : 2 ≤ W) (hL : n < 2^L) (he : e.natAbs < 2^W)
    (hf : f.natAbs < 2^W) (hc : f.natAbs.Coprime e.natAbs) (hw : w^e = y^f) :
    ∃ x : (ZMod n)ˣ, x^e = y ∧ (algorithm L W).M.run
      (ShamirRoot.request L W n e.natAbs f.natAbs w y (decide (f < 0)) (decide (0 ≤ e))) =
        PMF.pure (encodeTuple [toBits L (x : ZMod n).val]) := by
  have h4L : 4 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (n := 2) (by decide) hLW
  have h4W : 4 ≤ (2:ℕ)^W := Nat.pow_le_pow_right (n := 2) (by decide) hWW
  have hp := prepare_run L W n e.natAbs f.natAbs (w : ZMod n).val (y : ZMod n).val
    (decide (f < 0)) (decide (0 ≤ e)) hL he (by omega) (by omega)
  let z := n=1
  have finish (n' e' f' : ℕ) (w' y' x' : (ZMod n')ˣ) (sf se : Bool)
      (hnorm : words L W n e.natAbs f.natAbs (w : ZMod n).val (y : ZMod n).val
        (decide (f<0)) (decide (0≤e)) = encodeTuple [ShamirRoot.request L W n' e' f' w' y' sf se,[decide z]])
      (hr : (ShamirRoot.algorithm L W).M.run (ShamirRoot.request L W n' e' f' w' y' sf se) =
        PMF.pure (encodeTuple [toBits L (x' : ZMod n').val])) :
      (algorithm L W).M.run (ShamirRoot.request L W n e.natAbs f.natAbs w y (decide (f<0)) (decide (0≤e))) =
        PMF.pure (encodeTuple [toBits L (if decide z then 0 else (x' : ZMod n').val)]) := by
    rw [hnorm] at hp
    rw [algorithm, followed _ _ _ _ hp, followed _ _ _ _ (carried _ _ _ _ [[decide z]]
      (by simp [ShamirRoot.request,budget,encodeTuple_cons,encodeTuple_nil];omega) hr)]
    exact select_run .. 
  by_cases hn : n=1
  · subst n
    refine ⟨1,Subsingleton.elim _ _,?_⟩
    have one3 : (1 : ZMod 3).val = 1 := rfl
    have hz : (1 : ZMod 1).val = 0 := rfl
    by_cases hs : e.natAbs=0 ∨ e.natAbs=1
    · have h := simple L W 3 1 (decide (0≤e)) (by decide) (by omega) hWW
      have a := finish _ _ _ _ _ _ _ _ (by simp [-Int.natAbs_eq_zero,words,ShamirRoot.request,hs,one3,z]) h
      simpa [z,hz] using a
    · obtain ⟨x,_,hr⟩ := ShamirRoot.roots L W 3 e f 1 1 (by decide) (by omega) he hf (by omega) hc (by simp)
      have a := finish _ _ _ _ _ _ _ _ (by simp [-Int.natAbs_eq_zero,words,ShamirRoot.request,hs,one3,z]) hr
      simpa [z,hz] using a
  · have hn1 : 1 < n := by have := NeZero.ne n;omega
    by_cases hs : e.natAbs=0 ∨ e.natAbs=1
    · refine ⟨_,trivialExponent e f w y (by omega) hc hw,?_⟩
      have h := simple L W n y (decide (0≤e)) hn1 hL hWW
      have a := finish _ _ _ _ _ _ _ _ (by simp [-Int.natAbs_eq_zero,words,ShamirRoot.request,hs,hn,z]) h
      simpa [z,hn] using a
    · obtain ⟨x,hx,hr⟩ := ShamirRoot.roots L W n e f w y hn1 hL he hf (by omega) hc hw
      refine ⟨x,hx,?_⟩
      have a := finish _ _ _ _ _ _ _ _ (by simp [-Int.natAbs_eq_zero,words,ShamirRoot.request,hs,hn,z]) hr
      simpa [z,hn] using a


/-- Uniform time-plus-description bound. All factors are explicit polynomials
in the two widths, with degrees fixed by the division and Euclidean loops. -/
def costBound (L W : ℕ) :=
  let N := budget L W
  let R := KM*(200*N+200)^2
  let C := fun a b : ℕ => 500000*a*b
  let F := fun a : ℕ => Carry.onFirstFactor N*a
  let K := ShamirQuotient.K (2*W+1)
  let inv := C R (F (BezoutInverseMachine.bound W))
  let mul := C R (F (C (RSATDF.FSI.costF*((2*W+1)+1+1)^4) (AccumulatorBinding.unboxBound (2*W+1))))
  let div := C R (F (ShamirQuotient.bound (2*W+1)))
  let exp := C R (F (C (AccumulatorSignedPower.bound L W) (AccumulatorBinding.unboxBound L)))
  let last := C R (AccumulatorSignedPower.bound L K)
  C (preCost L W) (C (F (C inv (C mul (C div (C exp last))))) (postCost L W))

theorem cost (L W : ℕ) : (algorithm L W).M.cost ≤ costBound L W := (algorithm L W).cost

end Foundations.ShamirBoundary
