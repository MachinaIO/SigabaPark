import Definitions.Def_Foundations_GQExtractCost
import Definitions.Def_Foundations_SigmaPacket

/-! # Testing public GQ operands for membership in the unit group

The input consists of two W-bit fields, candidate followed by modulus.
The machine compares the candidate with the modulus and computes the integer
gcd. It accepts exactly the canonical representatives of units. -/
namespace Foundations.GQUnitCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GQTape
open ShamirRoot RSAHashWires RSAHashStages GQCost GQExtractCost MerkleBounds

noncomputable def gcdStage (W : ℕ) : Stage :=
  ⟨RSAHashGCD.machine W,BezoutInverseMachine.bound W,RSAHashGCD.cost W⟩
def operands (i j : ℕ) : Expr := .cat (.reg i) (.reg j)
def comparison (W : ℕ) := tuple [operands 1 0,.literal (true::toBits (2*W+2) 1)]
noncomputable def check (W : ℕ) : Stage :=
  seq (save [W,W] (operands 0 1) (RSAHashUnitBranch.diff true W))
    (seq (save [1,W,W] (operands 1 2) (gcdStage W))
      (seq (route [2*W+2,1,W,W] (comparison W))
        (seq (compareWords (2*W+3)) (route [1] (.reg 0)))))

theorem run_check (W n a : ℕ) (hn : 1<n) (hw : n<2^W) (ha : a<2^W) :
    (check W).M.run (encodeTuple [toBits W a,toBits W n]) =
      PMF.pure [decide (a<n ∧ a.Coprime n)] := by
  let g := a.gcd n
  let f := decide (a<n)
  let ws := [toBits W a,toBits W n]
  have hp : 0<W := by
    by_contra! h
    have : W=0 := by omega
    simp [this] at hw
    omega
  have l : (save [W,W] (operands 0 1) (RSAHashUnitBranch.diff true W)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple ([f]::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws])
    simpa [ws,operands,eval,RSAHashUnitBranch.diff,f] using RSAHashDifference.run_machine true W a n hp ha hw (by simp)
  have r : (save [1,W,W] (operands 1 2) (gcdStage W)).M.run (encodeTuple ([f]::ws)) =
      PMF.pure (encodeTuple (toBits (2*W+2) g::[f]::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws])
    simpa [gcdStage,operands,ws,eval,g] using RSAHashGCD.run_machine W a n ha hw hn
  have t := route_run [2*W+2,1,W,W] (comparison W) (toBits (2*W+2) g::[f]::ws) (by simp [ws])
  simp [comparison,operands,eval] at t
  change (route _ (comparison W)).M.run _ = PMF.pure (encodeTuple [f::toBits (2*W+2) g,true::toBits (2*W+2) 1]) at t
  have cmp := compare_run (2*W+3) (f::toBits (2*W+2) g) (true::toBits (2*W+2) 1) (by simp) (by simp)
  have hg : g<2^(2*W+2) := (Nat.gcd_le_right a (by omega : 0<n)).trans_lt
    (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have h1 : 1<2^(2*W+2) := Nat.one_lt_pow (by omega) (by decide)
  have eq : toBits (2*W+2) g=toBits (2*W+2) 1 ↔ g=1 := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simpa [ModArith.toBits_lt_val hg,ModArith.toBits_lt_val h1] using congrArg val h
  simp [eq,f,g,Nat.Coprime] at cmp
  change (compareWords (2*W+3)).M.run (encodeTuple [f::toBits (2*W+2) g,true::toBits (2*W+2) 1]) = _ at cmp
  rw [check,followed _ _ _ _ l,followed _ _ _ _ r,followed _ _ _ _ t,followed _ _ _ _ cmp]
  simpa [eval,Nat.Coprime] using route_run [1] (.reg 0) [[decide (a<n ∧ a.Coprime n)]] (by simp)

theorem bound {ι : Type} {z f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (check (f i)).bound) := by
  have hg : Poly z (fun i => (gcdStage (f i)).bound) := GQExtractCost.inv hf
  unfold check
  apply sqStage (sv _ _ _ ?_ ?_ (df true hf)) (sqStage (sv _ _ _ ?_ ?_ hg)
    (sqStage (rt _ _ ?_ ?_) (sqStage (cmp_bound (((MerkleBounds.const 2).mul hf).add (MerkleBounds.const 3))) (rt _ _ ?_ ?_))))
  all_goals simp only [bytes,width,tuple,comparison,operands,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

end Foundations.GQUnitCheck
