import Definitions.Def_Foundations_PairingPolynomialFE
/-! # Pairing calls in the quadratic functional decryptor
Each weighted term pairs both dual-basis coordinates. There is one
additional pairing between the header and the functional key. The
evaluator threads a call counter through the exact group operations. -/
namespace Foundations.PairingFEEvaluationCost
open Pairing PairingFunctionalEvaluation QuadraticPairingFE
variable (P : Certified.Params) {I : Type}
abbrev Counted := Ext × ℕ
def evaluateRow (ct : QuadraticPairingFE.Cipher I) (f : I × I → F P) (acc : Counted) (ij : I × I) : Counted :=
  let eval (x : BasePoint) (y : TwistPoint) (calls : ℕ) := (P.val.pair x y,calls+1)
  let l := eval (ct.lhs ij.1).1 (ct.rhs ij.2).1 acc.2
  let r := eval (ct.lhs ij.1).2 (ct.rhs ij.2).2 l.2
  (P.val.mul acc.1 (P.val.pow (P.val.mul l.1 r.1) (f ij).val),r.2)
def evaluate (ct : QuadraticPairingFE.Cipher I) (rows : List (I × I)) (f : I × I → F P) (key : TwistPoint) :=
  rows.foldl (evaluateRow P ct f) (P.val.pair ct.header key,1)
theorem exact_calls (ct : QuadraticPairingFE.Cipher I) (rows : List (I × I)) (f : I × I → F P) (key : TwistPoint) :
    evaluate P ct rows f key = (QuadraticPairingFE.decrypt P ct rows f key,1+2*rows.length) := by
  have fold (rs : List (I × I)) (acc : Counted) : rs.foldl (evaluateRow P ct f) acc =
      (weighted P rs acc.1 f (cell P ct),acc.2+2*rs.length) := by
    induction rs generalizing acc with
    | nil => simp [weighted]
    | cons i l ih =>
      rw [List.foldl_cons,ih]
      simp [evaluateRow,weighted,cell,List.foldl_cons]
      omega
  exact fold rows _
end Foundations.PairingFEEvaluationCost
