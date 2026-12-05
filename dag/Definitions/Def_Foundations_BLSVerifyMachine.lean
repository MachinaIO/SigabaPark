import Definitions.Def_Foundations_BLSPairingCalls
import Definitions.Def_Foundations_BLSKeyEncoding
import Definitions.Def_Foundations_GQCost

/-! # BLS pairing comparison on tapes

The inputs are the two framed pairing arguments. Each argument is consumed
by the same supplied evaluator. Its two target replies are compared with
the bounded word comparator. The bound includes routing and both calls. -/
namespace Foundations.BLSVerifyMachine
open SigabaNeo Cslib Pairing BLSGroupROM BLSPairingCalls ROM
open ShamirRoot RSAHashWires RSAHashStages GQTape MerkleBounds

noncomputable def evaluator (E : Machine) : Stage := ⟨E,E.cost,le_rfl⟩

noncomputable def verify (L T : ℕ) (E : Machine) : Stage :=
  seq (save [L,L] (.reg 0) (evaluator E))
    (seq (save [T,L,L] (.reg 2) (evaluator E))
      (seq (route [T,T,L,L] (pairArg 0 1)) (compareWords T)))

theorem run (L T : ℕ) (E : Machine) (x y ex ey : Word)
    (hx : x.length = L) (hy : y.length = L) (ha : ex.length = T) (hb : ey.length = T)
    (ax : E.run x = PMF.pure ex) (ay : E.run y = PMF.pure ey) :
    (verify L T E).M.run (encodeTuple [x,y]) = PMF.pure (encodeTuple [[decide (ey=ex)]]) := by
  have a := save_run [L,L] (.reg 0) (evaluator E) [x,y] ex (by simp [hx,hy])
    (by simpa [eval,evaluator] using ax)
  have b := save_run [T,L,L] (.reg 2) (evaluator E) [ex,x,y] ey (by simp [ha,hx,hy])
    (by simpa [eval,evaluator] using ay)
  have c := route_run [T,T,L,L] (pairArg 0 1) [ey,ex,x,y] (by simp [ha,hb,hx,hy])
  rw [verify,followed _ _ _ _ a,followed _ _ _ _ b,followed _ _ _ _ c]
  simpa [pairArg,eval] using
    compare_run T ey ex hb.le ha.le

theorem uniform_cost : ∃ K d : ℕ, ∀ (L T : ℕ) (E : Machine),
    (verify L T E).M.cost ≤ K*(L+T+E.cost+1)^d := by
  let size := fun i : ℕ × ℕ × Machine => i.1+i.2.1+i.2.2.cost
  have hl : Poly size (fun i => i.1) := linear (by intro i; dsimp [size]; omega)
  have ht : Poly size (fun i => i.2.1) := linear (by intro i; dsimp [size]; omega)
  have he : Poly size (fun i => (evaluator i.2.2).bound) :=
    linear (by intro i; dsimp [evaluator,size]; omega)
  have hh : Poly size (fun i => (verify i.1 i.2.1 i.2.2).bound) := by
    unfold verify
    apply GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ he)
      (GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ he)
        (GQCost.sqStage (GQCost.rt _ _ ?_ ?_) (GQCost.cmp_bound ht)))
    all_goals simp only [bytes,width,pairArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,
      List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,h⟩ := hh
  exact ⟨K,d,fun L T E => (Stage.cost _).trans (h (L,T,E))⟩

variable (P : Certified.Params)

def inputLen := 2*((2*P.val.curve.width+1)+(4*P.val.curve.width+1))+2
def targetLen := P.val.n*(2*P.val.curve.width)

theorem argument_len (c : Call P) : (argument P c).length = inputLen P := by
  have l := CurvePoint.point_len P.val.curve (BLSArithmetic.point P c.1.val)
  change (P.val.g1 c.1.val).length = _ at l
  have k : (P.val.g2 c.2.val).length = 4*P.val.curve.width+1 := by
    unfold Params.g2
    cases P.val.smul2 c.2.val P.val.gen2 <;> simp [Params.encTwist,Params.enc2,DLog.bitsLE] <;> omega
  simp [argument,enc_len,bytes,l,k,inputLen,CurvePoint.size]

theorem result_len (c : Call P) : (result P c).length = targetLen P := by
  have hp := (Params.primes_of_check P.property.1).1.pos
  have h := P.property.2 c.1 c.2
  change P.val.pair (BLSArithmetic.point P c.1.val) _ = _ at h
  have len (xs : Ext) : (P.val.encGT xs).length = xs.length*(2*P.val.curve.width) := by
    induction xs with
    | nil => simp [Params.encGT]
    | cons x xs ih =>
      simp only [Params.encGT,List.flatMap_cons,List.length_append] at *
      rw [ih]
      simp [Params.enc2,DLog.bitsLE,Nat.succ_mul,two_mul,Nat.add_comm]
  rw [result,h,len,(Target.reduced_pow _ hp _ _).1,targetLen]

theorem verify_encoded (E : BonehBoyen.Evaluator P.val) (sg r a : Scalar P) :
    (verify (inputLen P) (targetLen P) E.machine).M.run
      (encodeTuple [argument P (sg,one P),argument P (r,a)]) =
      PMF.pure (encodeTuple [[decide (result P (r,a) = result P (sg,one P))]]) :=
  run _ _ _ _ _ _ _ (argument_len P _) (argument_len P _) (result_len P _) (result_len P _)
    (E.law _ _) (E.law _ _)

theorem encoding_injective {xs ys : Ext} (hx : Target.Reduced P.val xs)
    (hy : Target.Reduced P.val ys) (eq : P.val.encGT xs = P.val.encGT ys) : xs=ys := by
  let good := fun x : F2 => x.1 < P.val.p ∧ x.2 < P.val.p
  have allgood (zs : Ext) (hz : Target.Reduced P.val zs) : ∀ x ∈ zs, good x := by
    intro x h
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
    subst x
    simpa only [good,Params.coeff,List.getElem?_eq_getElem hi,Option.getD_some] using
      hz.2 i (hz.1 ▸ hi)
  have recover (us vs : Ext) (len : us.length=vs.length) (hu : ∀ x ∈ us, good x)
      (hv : ∀ x ∈ vs, good x) (h : P.val.encGT us = P.val.encGT vs) : us=vs := by
    induction us generalizing vs with
    | nil => cases vs <;> simp_all
    | cons u us ih =>
      cases vs with
      | nil => simp at len
      | cons v vs =>
        have parts := BLSKeyEncoding.splitEq (a := P.val.enc2 u) (c := P.val.enc2 v)
          (by simp [Params.enc2,DLog.bitsLE]) h
        have uv := BLSKeyEncoding.enc2_inj P u v (hu u (by simp)) (hv v (by simp)) parts.1
        exact congrArg₂ List.cons uv
          (ih vs (by simpa using len) (fun x h => hu x (by simp [h]))
            (fun x h => hv x (by simp [h])) parts.2)
  exact recover xs ys (hx.1.trans hy.1.symm) (allgood _ hx) (allgood _ hy) eq

theorem verifier_correct (E : BonehBoyen.Evaluator P.val) (sg r a : Scalar P) :
    (verify (inputLen P) (targetLen P) E.machine).M.run
      (encodeTuple [argument P (sg,one P),argument P (r,a)]) =
      PMF.pure (encodeTuple [[decide (sg.val=r.val*a.val%P.val.q)]]) := by
  rw [verify_encoded]
  have hp := (Params.primes_of_check P.property.1).1.pos
  have reduce (c : Call P) : result P c = P.val.encGT (P.val.pow P.val.gtGen (c.1.val*c.2.val)) :=
    congrArg _ (P.property.2 c.1 c.2)
  have iff : result P (r,a) = result P (sg,one P) ↔ sg.val=r.val*a.val%P.val.q := by
    rw [reduce,reduce]
    simp only [one,Nat.mul_one]
    constructor
    · intro h
      exact (Target.faithful P sg r a).mp
        (encoding_injective P (Target.reduced_pow _ hp _ _) (Target.reduced_pow _ hp _ _) h.symm)
    · intro h
      exact congrArg _ ((Target.faithful P sg r a).mpr h).symm
  simp only [propext iff]

end Foundations.BLSVerifyMachine
