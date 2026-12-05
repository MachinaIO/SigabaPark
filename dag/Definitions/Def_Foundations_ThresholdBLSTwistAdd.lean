import Definitions.Def_Foundations_ThresholdBLSTwistCases

/-! Complete encoded addition on the certified G2 twist, including both identities and vertical chords. -/
namespace Foundations.ThresholdBLSTwistAdd
open SigabaNeo Turing Cslib Pairing CurveCase
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadraticCode ThresholdBLSTwistPorts ThresholdBLSTwistCases
variable (P : Certified.Params)
noncomputable def tangentOrZero := chooseBranch (layout P 4) (vertical P)
  (route (layout P 4) (.literal (P.val.encTwist none))) (ThresholdBLSTwistAffine.machine P true)
noncomputable def finite := chooseBranch (layout P 4) (equalX P) (tangentOrZero P) (ThresholdBLSTwistAffine.machine P false)

theorem finite_run (x y z t : F2) (hx : BLSKeyEncoding.good P x) (hy : BLSKeyEncoding.good P y)
    (hz : BLSKeyEncoding.good P z) (ht : BLSKeyEncoding.good P t) :
    (finite P).M.run (ThresholdBLSTwistAffine.registers P [x,y,z,t])=
      PMF.pure (P.val.encTwist (P.val.add2 (some (x,y)) (some (z,t)))) := by
  have l := lens P [x,y,z,t]
  rw [ThresholdBLSTwistAffine.registers,finite,run_branch (layout P 4) _ _ _ _ l _ (eq_run P x y z t hx hz)]
  by_cases e : x=z
  · subst z
    simp only [decide_true,ite_true]
    rw [tangentOrZero,run_branch (layout P 4) _ _ _ _ l _ (vertical_run P x y x t (by simpa using And.intro hx ⟨hy,hx,ht⟩))]
    by_cases v : F2.add P.val.p y t=(0,0)
    · simp only [v,decide_true,ite_true]
      simpa [eval,Params.add2,v] using route_run (layout P 4) (.literal (P.val.encTwist none)) _ l
    · simpa [ThresholdBLSTwistAffine.registers,Params.add2,ThresholdBLSTwistAffine.result,v] using ThresholdBLSTwistAffine.run P true x y x t hx hy hx ht
  · simpa [e,ThresholdBLSTwistAffine.registers,Params.add2,ThresholdBLSTwistAffine.result] using ThresholdBLSTwistAffine.run P false x y z t hx hy hz ht

noncomputable def machine :=
  let ks := [pointSize P,pointSize P]
  let both := ShamirRoot.seq (unpack P) (finite P)
  let left := chooseBranch ks (route ks (.take 1 (.reg 1))) both (route ks (.reg 0))
  chooseBranch ks (route ks (.take 1 (.reg 0))) left (route ks (.reg 1))

theorem run (u v : TwistPoint) (hu : BLSKeyEncoding.canonical P u) (hv : BLSKeyEncoding.canonical P v) :
    (machine P).M.run (encodeTuple [P.val.encTwist u,P.val.encTwist v])=
      PMF.pure (P.val.encTwist (P.val.add2 u v)) := by
  let ws := [P.val.encTwist u,P.val.encTwist v]
  let ks := [pointSize P,pointSize P]
  have l : ws.map List.length=ks := by simp [ws,ks,point_len]
  have tag (a : TwistPoint) : (P.val.encTwist a).take 1=[a.isSome] := by cases a <;> rfl
  have left : (route ks (.take 1 (.reg 0))).M.run (encodeTuple ws)=PMF.pure [u.isSome] :=
    (route_run _ _ _ l).trans (by simp [ws,eval,tag])
  have right : (route ks (.take 1 (.reg 1))).M.run (encodeTuple ws)=PMF.pure [v.isSome] :=
    (route_run _ _ _ l).trans (by simp [ws,eval,tag])
  rw [machine,run_branch ks _ _ _ _ l _ left]
  cases u with
  | none => exact (route_run _ _ _ l).trans (by rfl)
  | some xy =>
    simp only [Option.isSome_some,ite_true]
    rw [run_branch ks _ _ _ _ l _ right]
    cases v with
    | none => exact (route_run _ _ _ l).trans (by rfl)
    | some zt =>
      obtain ⟨x,y⟩ := xy
      obtain ⟨z,t⟩ := zt
      exact (followed _ _ _ _ (unpack_run P x y z t hu.1 hu.2 hv.1 hv.2)).trans (finite_run P x y z t hu.1 hu.2 hv.1 hv.2)

end Foundations.ThresholdBLSTwistAdd
