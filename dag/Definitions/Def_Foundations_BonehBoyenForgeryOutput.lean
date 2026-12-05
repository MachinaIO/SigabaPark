import Definitions.Def_Foundations_BonehBoyenPolynomialOracle
import Definitions.Def_Foundations_BonehBoyenPuncturedTape
import Definitions.Def_Foundations_BonehBoyenSearchWrapper

/-! # From a verified polynomial forgery to an assumption answer
The extractor operates on group elements. Synthetic division evaluates its
quotient using only the d+1 published points including the generator.
The common two-call curve circuit subtracts that quotient and applies the
public inverse coefficient. For q-SDH this produces the required source
point; for d-CDH it is paired with a corrected twist challenge.
-/
namespace Foundations.BonehBoyen.ForgeryOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints
variable {K G H T : Type} [Field K] [AddCommGroup G] [Module K G]
variable [AddCommGroup H] [Module K H] [AddCommGroup T] [Module K T]

def correct (v : K) (W D : G) := v⁻¹ • (W-D)

theorem quotient_difference (a m : K) (cs : List K) :
    evalPoly a cs-evalPoly m cs=(a-m)*quotientEval a m cs := by
  induction cs with
  | nil => simp [evalPoly,quotientEval]
  | cons c cs ih => simp only [evalPoly,quotientEval];linear_combination a*ih

theorem inverse_point (a m r w : K) (cs : List K) (B : G)
    (fresh : evalPoly m cs≠r) (verified : w*(a-m)+r=evalPoly a cs) :
    correct (evalPoly m cs-r) (w • B)
      (PolynomialOracle.quotient m cs (PolynomialOracle.powers a B 0 cs.length)) =
      (a-m)⁻¹ • B := by
  classical
  have hi : (w-quotientEval a m cs)*(a-m)=evalPoly m cs-r := by
    linear_combination verified + quotient_difference a m cs
  have hm : a-m≠0 := fun h => fresh (sub_eq_zero.mp (by simpa [h] using hi.symm))
  rw [correct,PolynomialOracle.compute,pow_zero,one_mul,←sub_smul,smul_smul]
  apply congrArg (fun x : K => x • B)
  rw [←one_div (a-m)]
  apply (eq_div_iff hm).mpr
  rw [mul_assoc,hi,inv_mul_cancel₀ (sub_ne_zero.mpr fresh)]

/-- Consume descending powers, starting at a^d G, to construct the lower
terms in the quotient of X^(d+2)-m^(d+2). -/
def tailPoint (m : K) (B : G) : List G → G
  | [] => m • B
  | X::xs => m • (X+tailPoint m B xs)

def descending (a : K) (B : G) : ℕ → List G
  | 0 => []
  | n+1 => a^(n+1) • B :: descending a B n

theorem tail_law (a m : K) (B : G) (d : ℕ) :
    tailPoint m B (descending a B d)=powerTail a m d • B := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [descending,tailPoint,ih,←add_smul,smul_smul,powerTail]

def target (pair : G → H → T) (m : K) (d : ℕ) (inv tail : G) (top base : H) :=
  pair inv (top-m^(d+2) • base) - pair tail base

theorem dcdh_output (pair : G → H → T) (B : G) (C : H) (V : T)
    (bil : ∀ x y : K, pair (x • B) (y • C)=(x*y) • V)
    (a m r w h : K) (cs : List K) (d : ℕ)
    (fresh : evalPoly m cs≠r) (verified : w*(a-m)+r=evalPoly a cs) :
    target pair m d (correct (evalPoly m cs-r) (w • B)
      (PolynomialOracle.quotient m cs (PolynomialOracle.powers a B 0 cs.length)))
      (tailPoint m B (descending a B d)) ((h*a^(d+2)) • C) (h • C) = (h*a^(d+1)) • V := by
  have hm : a-m≠0 := by
    intro e
    have eq := sub_eq_zero.mp e
    subst m
    exact fresh (by simpa using verified.symm)
  have power : a^(d+2)-m^(d+2)=(a-m)*(a^(d+1)+powerTail a m d) := by
    induction d with
    | zero => simp [powerTail];ring
    | succ d ih => simp only [powerTail,pow_succ] at ih ⊢;linear_combination m*ih
  rw [target,inverse_point _ _ _ _ _ _ fresh verified,tail_law,smul_smul,←sub_smul,bil,bil,←sub_smul]
  congr 1
  field_simp [hm]
  linear_combination h*power

def sizes (P : CP) := [P.val.q.log2+1,CurvePoint.size P.val.curve,CurvePoint.size P.val.curve]
noncomputable def circuit (P : CP) :=
  let slots := sizes P
  let diff := PuncturedTape.call P slots (.literal (PuncturedTape.word P (-1))) (.reg 2) (.reg 1)
  ShamirRoot.seq diff (ShamirRoot.seq
    (route (CurvePoint.size P.val.curve :: slots) (tuple [.reg 1,.reg 0,PuncturedTape.zero P]))
    (CurveScalar.machine P.val.curve P.val.q.log2))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
theorem clock (P : CP) (v w d : F P) :
    (circuit P).M.cost ≤ (circuit P).bound ∧
    (circuit P).M.run (encodeTuple [PuncturedTape.word P v,P.val.g1 w.val,P.val.g1 d.val]) =
      PMF.pure (P.val.g1 (v*(w-d)).val) := by
  refine ⟨(circuit P).cost,?_⟩
  let xs := [PuncturedTape.word P v,P.val.g1 w.val,P.val.g1 d.val]
  have len (x : F P) : (P.val.g1 x.val).length=CurvePoint.size P.val.curve := CurvePoint.point_len ..
  have ls : xs.map List.length=sizes P := by simp [xs,sizes,PuncturedTape.word,len]
  have first := save_run (sizes P)
    (tuple [.literal (PuncturedTape.word P (-1)),.reg 2,.reg 1])
    (CurveScalar.machine P.val.curve P.val.q.log2) xs (P.val.g1 (w+(-1)*d).val) ls
    (by simpa [xs,eval_tuple,eval,PuncturedTape.word] using (PuncturedPoints.clock P (-1) d w).2)
  simp only [neg_one_mul,←sub_eq_add_neg] at first
  have joined := route_run (CurvePoint.size P.val.curve :: sizes P)
    (tuple [.reg 1,.reg 0,PuncturedTape.zero P]) (P.val.g1 (w-d).val::xs) (by simp [len,ls])
  change (circuit P).M.run (encodeTuple xs)=_
  rw [circuit,PuncturedTape.call,followed _ _ _ _ first,followed _ _ _ _ joined]
  simpa [eval_tuple,eval,PuncturedTape.zero,xs,PuncturedTape.word] using (PuncturedPoints.clock P v (w-d) 0).2

end Foundations.BonehBoyen.ForgeryOutput
