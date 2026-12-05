import Definitions.Def_Foundations_BLSAggregateBound
import Definitions.Def_Foundations_BLSAdmission

/-! # Install the raw co-CDH challenge and initial quota on tape -/
namespace Foundations.BLSChallengeInstall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM
open Yao.PrepWriter GlueP GGMHM

def writer (n k Q : ℕ) := tuple [slice 0 n k,slice 0 0 n,slice 0 (n+k) n,lit (List.replicate Q true),lit []]
noncomputable def machine (n k Q : ℕ) := boundedM ((writer n k Q).code 0) (n+k+n)

theorem run (n k Q : ℕ) (u pk v : List Bool) (hu : u.length=n) (hk : pk.length=k) (hv : v.length=n) :
    (machine n k Q).run (u++pk++v) = PMF.pure (encodeTuple [pk,u,v,List.replicate Q true,[]]) := by
  have sz : (u++pk++v).length≤n+k+n+1 := by simp [hu,hk,hv]; omega
  have h := (writer n k Q).run_code 0 (inputStore 0 (u++pk++v)) (by simp [inputStore,Function.update_apply])
  rw [machine,run_boundedM _ ((writer n k Q).lf _) ((writer n k Q).cf _),List.take_of_length_le sz,h]
  have lens := List.length_append (as:=u) (bs:=pk)
  simp only [put,Function.update_self,Yao.QueryBytes.enc_zero,writer,value_tuple,List.map_cons,List.map_nil,
    slice,lit,env,port,inputStore,Function.update_apply,List.nil_append,List.drop_zero]
  simp only [show (41 : Fin 42) ≠ 0 from by decide,show (⟨(0:Fin 40).val,by decide⟩ : Fin 42) = 0 from rfl,
    if_false,if_true,List.nil_append]
  have h₃ : (u++pk++v).drop (n+k) = v := by
    rw [←hu,←hk,←lens,List.drop_append_length]
  rw [h₃,List.append_assoc,←hu, List.drop_append_length,←hk, List.take_append_length,List.take_append_length,hu,←hv,List.take_length]

theorem installed (P : Certified.Params) (Q : ℕ) (a b : Scalar P) :
    (machine (2*P.val.curve.width+1) (4*P.val.curve.width+1) Q).run
      (P.val.g1 a.val ++ P.val.g2 a.val ++ P.val.g1 b.val) =
      PMF.pure (encodeTuple [P.val.g2 a.val,P.val.g1 a.val,P.val.g1 b.val,List.replicate Q true,[]]) :=
  run _ _ _ _ _ _ (CurvePoint.point_len ..) (BLSReference.g2_len ..) (CurvePoint.point_len ..)

theorem cost : ∃ K : ℕ, ∀ n k Q, (machine n k Q).cost ≤ K*(n+k+Q+1)^2 := by
  refine ⟨(KM+6*3^42*65*241)*160^2,fun n k Q => ?_⟩
  apply (cost_boundedM_le _ ((writer n k Q).lf _) _).trans
  rw [Nat.mul_assoc (KM+6*3^42*65*241) (160^2),←Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := (writer n k Q).count 0
  generalize ((writer n k Q).code 0).pcount = c at h ⊢
  simp [writer,tuple,cat,framed,slice,lit] at h
  omega

end Foundations.BLSChallengeInstall
