import Definitions.Def_Foundations_ThresholdBLSTwistAdd
import Definitions.Def_Foundations_CurveRound

/-! A clocked G2 double-and-add round with a runtime scalar and accumulator. -/
namespace Foundations.ThresholdBLSTwistRound
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open RSAHashStages RSAHashWires ShamirRoot CurveCase ThresholdBLSTwistPorts
def slots (P : Certified.Params) (T : ℕ) := [T+1,pointSize P,pointSize P]
def registers (P : Certified.Params) (T n : ℕ) (U B : TwistPoint) := [toBits (T+1) n,P.val.encTwist U,P.val.encTwist B]
theorem lens (P : Certified.Params) (T n : ℕ) (U B : TwistPoint) : (registers P T n U B).map List.length=slots P T := by
  simp [registers,slots,point_len]
def shifted : Expr := .cat (.drop 1 (.reg 2)) (.literal [false])
noncomputable def sum (P : Certified.Params) (T : ℕ) :=
  ShamirRoot.seq (route (slots P T) (tuple [.reg 2,.reg 1])) (ThresholdBLSTwistAdd.machine P)
noncomputable def selected (P : Certified.Params) (T : ℕ) :=
  let ks := slots P T
  chooseBranch ks (route ks (.take 1 (.reg 0))) (sum P T) (route ks (.reg 2))
noncomputable def roundM (P : Certified.Params) (T : ℕ) :=
  let ks := slots P T
  ShamirRoot.seq (save ks .input (selected P T))
    (ShamirRoot.seq (save (pointSize P::ks) (tuple [.reg 2,.reg 2]) (ThresholdBLSTwistAdd.machine P))
      (route (pointSize P::pointSize P::ks) (tuple [shifted,.reg 0,.reg 1])))

theorem select_run (P : Certified.Params) (T n : ℕ) (U B : TwistPoint)
    (hU : BLSKeyEncoding.canonical P U) (hB : BLSKeyEncoding.canonical P B) :
    (selected P T).M.run (encodeTuple (registers P T n U B)) =
      PMF.pure (P.val.encTwist (if n%2=1 then P.val.add2 B U else B)) := by
  have l := lens P T n U B
  have bit : (route (slots P T) (.take 1 (.reg 0))).M.run (encodeTuple (registers P T n U B))=
      PMF.pure [decide (n%2=1)] := (route_run _ _ _ l).trans (by simp [registers,eval,toBits,Nat.mod_two_ne_zero])
  rw [selected,run_branch _ _ _ _ _ l _ bit]
  by_cases hn : n%2=1
  · simp only [hn,decide_true,ite_true]
    have arg : (route (slots P T) (tuple [.reg 2,.reg 1])).M.run (encodeTuple (registers P T n U B))=
        PMF.pure (encodeTuple [P.val.encTwist B,P.val.encTwist U]) :=
      (route_run _ _ _ l).trans (by simp [registers,eval_tuple,eval])
    exact (followed _ _ _ _ arg).trans (ThresholdBLSTwistAdd.run P B U hB hU)
  · simp only [hn,decide_false,Bool.false_eq_true,ite_false]
    exact (route_run _ _ _ l).trans (by rfl)

theorem step_run (P : Certified.Params) (T n : ℕ) (U B : TwistPoint)
    (hn : n<2^(T+1)) (hU : BLSKeyEncoding.canonical P U) (hB : BLSKeyEncoding.canonical P B) :
    (roundM P T).M.run (encodeTuple (registers P T n U B)) =
      PMF.pure (encodeTuple (registers P T (n/2) (P.val.add2 U U) (if n%2=1 then P.val.add2 B U else B))) := by
  let C := if n%2=1 then P.val.add2 B U else B
  let ws := registers P T n U B
  have l := lens P T n U B
  have pick := save_run (slots P T) .input (selected P T) ws (P.val.encTwist C) l (select_run P T n U B hU hB)
  have l₁ : (P.val.encTwist C::ws).map List.length=pointSize P::slots P T := by simp [point_len,l,ws]
  have dbl : (ThresholdBLSTwistAdd.machine P).M.run (eval id (encodeTuple (P.val.encTwist C::ws)) (P.val.encTwist C::ws) (tuple [.reg 2,.reg 2])) =
      PMF.pure (P.val.encTwist (P.val.add2 U U)) := by
    simpa [eval_tuple,eval,ws,registers] using ThresholdBLSTwistAdd.run P U U hU hU
  have l₂ : (P.val.encTwist (P.val.add2 U U)::P.val.encTwist C::ws).map List.length=pointSize P::pointSize P::slots P T := by
    simp [point_len,l,ws]
  rw [roundM,followed _ _ _ _ pick,followed _ _ _ _ (save_run _ _ _ _ _ l₁ dbl),route_run _ _ _ l₂]
  simp [shifted,eval_tuple,eval,ws,registers,CurveRound.shift_word T n hn,C]

end Foundations.ThresholdBLSTwistRound
