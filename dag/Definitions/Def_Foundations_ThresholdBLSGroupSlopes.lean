import Definitions.Def_Foundations_ThresholdBLSSolverBudget
import Definitions.Def_Foundations_ThresholdBLSShamirSetupBudget

/-! Turn the packed solver output into the actual fixed-width slope tape used
by the G1 and G2 row processors. -/
namespace Foundations.ThresholdBLSGroupSlopes
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open ShamirRoot RSAHashStages RSAHashWires ThresholdBLSRowTape ThresholdBLSSelection
open ThresholdSpanTape ThresholdBLSGroupReply PrimeShamirTapeSchemes
variable (P : Certified.Params) {n d : ℕ} (counts : Fin n → ℕ)
variable (M : Row counts → Linear P.val.q d)
abbrev w := CurveField.W P.val.q
noncomputable def coeff (i : Fin (order counts).length) : Fin (d+1) → F P :=
  Fin.cons (coefficients (M (row counts i))).1 (coefficients (M (row counts i))).2
noncomputable def args (d : ℕ) := route [1,w P*d] (.cat (.literal (toBits (w P) (1 : F P).val)) (.reg 1))
def narrow (m : ℕ) := ThresholdBLSMaskWords.concat (List.ofFn (fun j : Fin m =>
  Expr.take (k P) (.drop (j.val*w P) .input)))
noncomputable def finish (m : ℕ) := routeN (w P*m) [] (narrow P m)
noncomputable def post := ((args P d).M.andThenLin (ThresholdGSFlatVector.dots (w P) (coeff P counts M)).M).andThenLin
  (finish P (order counts).length).M
noncomputable def machine := (ThresholdBLSGroupedSolve.machine counts M).andThenLin (post P counts M)

theorem canonical (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,(ThresholdBLSGroupedSolve.machine counts M).run (List.ofFn fun i => decide (i∈J))=
      PMF.pure (ThresholdSpanSolverStep.output true u) ∧ ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  obtain ⟨u,sol,ok⟩ := ThresholdBLSPackedKernel.kernel counts M J denied
  obtain ⟨b,x,out,e⟩ := ThresholdSpanCompleteSolver.law (ThresholdBLSKernelLayout.atRow counts M J)
  unfold ThresholdSpanSolverStep.agrees at e
  rw [ThresholdBLSKernelLayout.list_rows,sol] at e
  cases b <;> simp_all only [Bool.false_eq_true,if_false,reduceCtorEq,ite_true,Option.some.injEq]
  subst x
  exact ⟨u,by rw [ThresholdBLSGroupedSolve.machine,Machine.run_andThenLin,ThresholdBLSKernelLayout.launch,PMF.pure_bind];exact out,ok⟩

theorem packHead (u : Fin d → F P) : pack (w P) (Fin.cons 1 u)=toBits (w P) (1 : F P).val++pack (w P) u := by
  simp [pack,List.ofFn_succ]
theorem reducedWidth : k P≤w P := by
  change P.val.q.log2+1≤P.val.q.size+1
  have := (Nat.log2_lt (NeZero.ne P.val.q)).2 (Nat.lt_size_self P.val.q)
  omega

theorem finish_run {m : ℕ} (v : Fin m → F P) : (finish P m).M.run (pack (w P) v)=PMF.pure (pack (k P) v) := by
  rw [finish,routeN,routing _ _ _ _ (pack_length ..)]
  apply congrArg PMF.pure
  simp only [narrow,ThresholdBLSMaskWords.eval_concat,List.map_ofFn,Function.comp_def]
  unfold pack
  congr 1
  apply congrArg List.ofFn
  funext j
  change ((pack (w P) v).drop (j.val*w P)).take (k P)=toBits (k P) (v j).val
  have h := congrArg (List.take (k P)) (ThresholdGSFlatVector.slice (w P) v j)
  simpa [List.take_take,Nat.min_eq_left (reducedWidth P),ModArith.take_toBits _ _ _ (reducedWidth P)] using h

theorem post_run (u : Fin d → F P) :
    (post P counts M).run (ThresholdSpanSolverStep.output true u)=PMF.pure (pack (k P) (fun i => M (row counts i) (1,u))) := by
  have head : (args P d).M.run (ThresholdSpanSolverStep.output true u)=PMF.pure (pack (w P) (Fin.cons 1 u)) := by
    unfold args ThresholdSpanSolverStep.output
    rw [route_run _ _ _ (by simp [pack_length]),packHead]
    simp [eval]
  have cap : 2*P.val.q≤2^(w P) := by
    have h := Nat.lt_size_self P.val.q
    change 2*P.val.q≤2^(P.val.q.size+1)
    rw [pow_succ];omega
  rw [post,Machine.run_andThenLin,Machine.run_andThenLin,head,PMF.pure_bind,ThresholdGSFlatVector.dot_run _ cap,PMF.pure_bind,finish_run]
  congr 2
  funext i
  simp [coeff,Fin.sum_univ_succ,←coefficients_eval,PrimeShamirWords.eval]

theorem run (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,(machine P counts M).run (List.ofFn fun i => decide (i∈J))=
      PMF.pure (pack (k P) (fun i => M (row counts i) (1,u))) ∧ ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  obtain ⟨u,h,ok⟩ := canonical P counts M J denied
  exact ⟨u,by rw [machine,Machine.run_andThenLin,h,PMF.pure_bind,post_run],ok⟩
open MerkleBounds GQCost ThresholdBLSBudgetRules
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem budget {ι : Type} {z : ι → ℕ} (p : ι → Certified.Params) (N D : ι → ℕ)
    (c : ∀ i, Fin (N i) → ℕ) (m : ∀ i, Row (c i) → Linear (p i).val.q (D i))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i))) (hn : Poly z N) (hd : Poly z D)
    (hr : Poly z (fun i => (List.ofFn (c i)).sum)) : Poly z (fun i => (machine (p i) (c i) (m i)).cost) := by
  have hk := kPoly p hp
  have hw : Poly z (fun i => w (p i)) := by
    apply (hk.add (MerkleBounds.const 1)).of_le
    intro i
    have h := Nat.size_le.2 (Nat.lt_log2_self (n := (p i).val.q))
    change (p i).val.q.size+1≤(p i).val.q.log2+1+1
    omega
  have hs : Poly z (fun i => (p i).val.q.size) := hw.of_le (fun _ => Nat.le_succ _)
  have nr : Poly z (fun i => (order (c i)).length) := by simpa only [length_order] using hr
  obtain ⟨a,e,solve⟩ := ThresholdBLSSolverBudget.unconditional
  have sol : Poly z (fun i => (ThresholdBLSGroupedSolve.machine (c i) (m i)).cost) :=
    ((MerkleBounds.const a).mul (((((hn.add hr).add hd).add hs).add (MerkleBounds.const 2)).pow e)).of_le (fun i => solve (c i) (m i))
  have ar : Poly z (fun i => (args (p i) (D i)).bound) := by
    apply rt <;> simp [bytes,width,length_toBits] <;> polycost
  have dr : Poly z (fun i => (ThresholdGSFlatVector.dots (w (p i)) (coeff (p i) (c i) (m i))).bound) := by
    unfold ThresholdGSFlatVector.dots PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
    dsimp only
    polycost
  have endcap : Poly z (fun i => (finish (p i) (order (c i)).length).bound) := by
    apply wire (hw.mul nr)
    apply (nr.mul hk).of_le
    intro i
    apply ThresholdBLSSetupBudget.concat
    intro j
    exact Nat.min_le_left ..
  exact GenericThresholdSig.KeyGenTape.seqCost sol (GenericThresholdSig.KeyGenTape.seqCost
    (GenericThresholdSig.KeyGenTape.seqCost (actual (s:=fun i => args (p i) (D i)) ar)
      (actual (s:=fun i => ThresholdGSFlatVector.dots (w (p i)) (coeff (p i) (c i) (m i))) dr))
    (actual (s:=fun i => finish (p i) (order (c i)).length) endcap))
end Foundations.ThresholdBLSGroupSlopes
