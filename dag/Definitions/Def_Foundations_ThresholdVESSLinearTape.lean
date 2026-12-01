import Definitions.Def_Foundations_ThresholdVESSSimPrecision
import Definitions.Def_Foundations_ThresholdElGamalInterpolationTape

/-! Compile a public coefficient matrix into one modular product worker.
Every row uses the same exponent schedule. Inactive blocks are filled with
the group identity by the public router. -/
namespace Foundations.ThresholdVESSLinearTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open ThresholdElGamalFull
open ThresholdVESSBoardTape (flat field)
open ThresholdElGamalInterpolationTape (powers product_ofFn)
variable {q P n m : ℕ} [Fact q.Prime] [NeZero P]

def catWords : List Expr → Expr
  | [] => .literal []
  | e::es => .cat e (catWords es)
theorem cat_eval (w : List Bool) (ws : List (List Bool)) (es : List Expr) :
    RSAHashWires.eval id w ws (catWords es)=(es.map (RSAHashWires.eval id w ws)).flatten := by
  induction es <;> simp_all [catWords,eval]
def slot (j : Fin (m*n)) : Fin m × Fin n := finProdFinEquiv.symm j
def exps (b : ℕ) (A : Fin m → Fin n → ZMod q) := powers b (m*n) (fun j => A (slot j).1 (slot j).2)
def args (w : ℕ) (i : Fin m) := catWords (List.ofFn (fun j : Fin (m*n) =>
  if (slot j).1=i then ThresholdVESSBoardTape.read w ((slot j).2.val*w) 0 else .literal (toBits w 1)))
def limit (w n m : ℕ) := m*(2*(m*n*w)+1)
noncomputable def machine (P w b : ℕ) (A : Fin m → Fin n → ZMod q) :=
  (route [w*n] (tuple (List.ofFn (args (n:=n) w : Fin m → Expr)))).M.andThenLin
    (GenericThresholdSig.MapTape.applyAll (ThresholdPowerProductTape.machine w P (exps b A))
      (GGMHM.idM (m*(2*w+1))) (limit w n m) m)
def evaluate (a : Fin n → ZMod q) (v : Fin n → (ZMod P)ˣ) := ∏ j,power (v j) (a j)

theorem run (w b : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : q≤2^b) (A : Fin m → Fin n → ZMod q) (v : Fin n → (ZMod P)ˣ) :
    (machine P w b A).run (encodeTuple [ThresholdVESSSimBatch.bases w v])=
      PMF.pure (encodeTuple (List.ofFn fun i => ThresholdRSAUnitTape.word w (evaluate (A i) v))) := by
  let W := ThresholdRSAUnitTape.word (n:=P) w
  let vs := ThresholdVESSSimBatch.bases w v
  let xs := fun (i : Fin m) (j : Fin (m*n)) => if (slot j).1=i then v (slot j).2 else 1
  let packet := fun i => ThresholdPowerProductTape.words w (ThresholdElGamalInterpolationTape.bases (m*n) (xs i))
  let out := fun i => W (evaluate (A i) v)
  have length (z : (ZMod P)ˣ) : (W z).length=w := by simp [W,ThresholdRSAUnitTape.word]
  have len : [vs].map List.length=[w*n] := by simp [vs]
  have arg (i : Fin m) : RSAHashWires.eval id (encodeTuple [vs]) [vs] (args (n:=n) w i)=packet i := by
    simp only [args,cat_eval,List.map_ofFn,packet,ThresholdPowerProductTape.words,ThresholdElGamalInterpolationTape.bases]
    apply congrArg List.flatten;apply congrArg List.ofFn;funext j
    by_cases e : (slot j).1=i
    · simp only [Function.comp_apply,e,ite_true,ThresholdVESSBoardTape.read,eval,xs,List.getElem?_cons_zero,Option.getD_some]
      exact field _ (fun j => length (v j)) _
    · simp [e,xs,RSAHashWires.eval,Function.comp_def,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]
  have one (i : Fin m) : (ThresholdPowerProductTape.machine w P (exps b A)).run (packet i)=PMF.pure (out i) := by
    dsimp only [packet]
    rw [ThresholdPowerProductTape.law hn hw _ _ (by simp [exps,powers,ThresholdElGamalInterpolationTape.bases]),exps,product_ofFn hb]
    apply congrArg PMF.pure
    have red : (∏ j : Fin (m*n),(xs i j)^(A (slot j).1 (slot j).2).val)=evaluate (A i) v := by
      rw [←finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
      have ss (a : Fin m) (b : Fin n) : slot (finProdFinEquiv (a,b))=(a,b) := finProdFinEquiv.symm_apply_apply _
      simp only [xs,Function.comp_apply,ss]
      rw [Finset.prod_eq_single i]
      · simp [evaluate,power]
      · intro h _ ne;simp [ne]
      · simp
    rw [red];rfl
  have rt := route_run _ (tuple (List.ofFn (args (n:=n) w : Fin m → Expr))) _ len
  simp only [eval_tuple,List.map_ofFn,Function.comp_def,arg] at rt
  have cap : (encodeTuple (List.ofFn packet)).length≤limit w n m := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro z hz;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simp [packet,ThresholdPowerProductTape.words,ThresholdElGamalInterpolationTape.bases,List.length_flatten,
      List.map_ofFn,Function.comp_def,Nat.mul_comm]
  have calls : (List.ofFn packet).map (ThresholdPowerProductTape.machine w P (exps b A)).run=(List.ofFn out).map PMF.pure := by
    simp only [List.map_ofFn];apply congrArg List.ofFn;funext i;exact one i
  have bat := GenericThresholdSig.MapTape.applyAll_run (ThresholdPowerProductTape.machine w P (exps b A))
    (GGMHM.idM (m*(2*w+1))) (List.ofFn packet) _ cap
  rw [List.length_ofFn,calls,GenericThresholdDec.seq_pure,PMF.pure_bind,GGMHM.run_idM] at bat
  · rw [machine,Machine.run_andThenLin,rt,PMF.pure_bind];exact bat
  · apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro z hz;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz;exact (length _).le

end Foundations.ThresholdVESSLinearTape
