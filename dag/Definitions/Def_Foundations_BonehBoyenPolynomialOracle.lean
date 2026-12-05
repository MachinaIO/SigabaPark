import Definitions.Def_Foundations_BonehBoyenSGOracle

/-! # Polynomial signing transcripts for the d-CDH reduction
The responder evaluates the synthetic quotient using only published source
powers and its known coefficients. Repeated queries receive identical answers.
The comparison for the exceptional message is delegated to the public key.
-/
namespace Foundations.BonehBoyen.PolynomialOracle
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

def quotient (m : F) : List F → List G → G
  | _::cs, p::ps => evalPoly m cs • p + quotient m cs ps
  | _,_ => 0

def powers (a : F) (B : G) (i n : ℕ) := (List.range n).map fun j => a^(i+j) • B

theorem compute (a m : F) (B : G) (cs : List F) (i : ℕ) :
    quotient m cs (powers a B i cs.length) = (a^i*quotientEval a m cs) • B := by
  induction cs generalizing i with
  | nil => simp [quotient,quotientEval,powers]
  | cons k cs ih =>
    have grow : powers a B i (cs.length+1)=a^i • B :: powers a B (i+1) cs.length := by
      simp only [powers,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero,List.cons.injEq,true_and]
      congr 1; funext j
      rw [Function.comp_apply,show i+j.succ=i+1+j by omega]
    rw [List.length_cons,grow,quotient,ih,smul_smul,← add_smul,quotientEval,pow_succ]
    congr 1;ring

def response (B : G) (cs : List F) (ps : List G) (exception : F → Bool) (m : F) :=
  (evalPoly m cs, if exception m then 0 else quotient m cs ps)

theorem honest (a m : F) (B : G) (cs : List F) (ex : F → Bool)
    (he : ∀ x, ex x=decide (a=x)) :
    response B cs (powers a B 0 cs.length) ex m =
      Prod.map id (fun z : F => z • B) (sgSign a (evalPoly a cs) m (evalPoly m cs)) := by
  have diff (l : List F) : evalPoly a l-evalPoly m l=(a-m)*quotientEval a m l := by
    induction l with
    | nil => simp [evalPoly,quotientEval]
    | cons c cs ih => simp only [evalPoly,quotientEval];linear_combination a*ih
  by_cases h : a=m
  · subst m; simp [response,sgSign,he]
  · have div : (evalPoly a cs-evalPoly m cs)/(a-m)=quotientEval a m cs := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      simpa [mul_comm] using diff cs
    simp [response,sgSign,he,h,compute,div]

/-- The law includes the verifier's full signing journal for every adaptive
machine, including cap rejections and repeated messages. -/
theorem transcript (p : Signature.Params) (Q : ℕ) (a : F) (B : G) (cs : List F)
    (ex : F → Bool) (he : ∀ x, ex x=decide (a=x)) (read : Word → F)
    (encode : F × G → Word) (pk : Word) (A : Machine 1) :
    A.runWith (AdaptiveForgery.oracle p Q (fun w => PMF.pure
      (encode (response B cs (powers a B 0 cs.length) ex (read w)))))
      (encodeTuple [Signature.paramsWord p,pk]) [] =
    A.runWith (AdaptiveForgery.oracle p Q (fun w => PMF.pure (encode
      (Prod.map id (fun z : F => z • B) (sgSign a (evalPoly a cs) (read w) (evalPoly (read w) cs))))))
      (encodeTuple [Signature.paramsWord p,pk]) [] := by
  simp only [honest a _ B cs ex he]

end Foundations.BonehBoyen.PolynomialOracle
