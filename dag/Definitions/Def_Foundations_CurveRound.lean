import Definitions.Def_Foundations_CurvePoint

/-! # One bounded double-and-add step with a runtime scalar -/
namespace Foundations.CurveRound
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot CurveField CurveAffine CurveCase CurvePoint
def slots (P : EC) (T : ℕ) := [T+1,size P,size P]
def registers (P : EC) (T n : ℕ) (U B : Pt) := [toBits (T+1) n,P.encPoint U,P.encPoint B]
theorem lens (P : EC) (T n : ℕ) (U B : Pt) : (registers P T n U B).map List.length=slots P T := by
  simp [registers,slots,point_len]
def shifted : Expr := .cat (.drop 1 (.reg 2)) (.literal [false])
noncomputable def sum (P : EC) (T : ℕ) :=
  ShamirRoot.seq (route (slots P T) (tuple [.reg 2,.reg 1])) (addition P)
noncomputable def selected (P : EC) (T : ℕ) :=
  let ks := slots P T
  chooseBranch ks (route ks (.take 1 (.reg 0))) (sum P T) (route ks (.reg 2))
noncomputable def roundM (P : EC) (T : ℕ) :=
  let ks := slots P T
  ShamirRoot.seq (save ks .input (selected P T))
    (ShamirRoot.seq (save (size P::ks) (tuple [.reg 2,.reg 2]) (addition P))
      (route (size P::size P::ks) (tuple [shifted,.reg 0,.reg 1])))

theorem select_run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (T n : ℕ) (U B : Pt)
    (hU : reduced P U) (hB : reduced P B) :
    (selected P T).M.run (encodeTuple (registers P T n U B)) =
      PMF.pure (P.encPoint (if n%2=1 then P.add B U else B)) := by
  have l := lens P T n U B
  have bit : (route (slots P T) (.take 1 (.reg 0))).M.run (encodeTuple (registers P T n U B))=
      PMF.pure [decide (n%2=1)] := (route_run _ _ _ l).trans (by simp [registers,eval,toBits,Nat.mod_two_ne_zero])
  rw [selected,run_branch _ _ _ _ _ l _ bit]
  by_cases hn : n%2=1
  · simp only [hn,decide_true,ite_true]
    have arg : (route (slots P T) (tuple [.reg 2,.reg 1])).M.run (encodeTuple (registers P T n U B))=
        PMF.pure (encodeTuple [P.encPoint B,P.encPoint U]) :=
      (route_run _ _ _ l).trans (by simp [registers,eval_tuple,eval])
    exact (followed _ _ _ _ arg).trans (addition_run P hp ha B U hB hU)
  · simp only [hn,decide_false,Bool.false_eq_true,ite_false]
    exact (route_run _ _ _ l).trans (by rfl)

theorem shift_word (T n : ℕ) (hn : n<2^(T+1)) :
    (toBits (T+1) n).tail ++ [false] = toBits (T+1) (n/2) := by
  change toBits T (n/2) ++ [false] = _
  apply RSATDF.InvModP.word_eq (by simp)
  rw [DHM.val_append_false,ModArith.toBits_lt_val (by rw [pow_succ] at hn;omega : n/2<2^T)]

theorem step_run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (T n : ℕ) (U B : Pt)
    (hn : n<2^(T+1)) (hU : reduced P U) (hB : reduced P B) :
    (roundM P T).M.run (encodeTuple (registers P T n U B)) =
      PMF.pure (encodeTuple (registers P T (n/2) (P.add U U) (if n%2=1 then P.add B U else B))) := by
  let C := if n%2=1 then P.add B U else B
  let ws := registers P T n U B
  have l := lens P T n U B
  have pick := save_run (slots P T) .input (selected P T) ws (P.encPoint C) l (select_run P hp ha T n U B hU hB)
  have l₁ : (P.encPoint C::ws).map List.length=size P::slots P T := by simp [point_len,l,ws]
  have dbl : (addition P).M.run (eval id (encodeTuple (P.encPoint C::ws)) (P.encPoint C::ws) (tuple [.reg 2,.reg 2])) =
      PMF.pure (P.encPoint (P.add U U)) := by
    simpa [eval_tuple,eval,ws,registers] using addition_run P hp ha U U hU hU
  have l₂ : (P.encPoint (P.add U U)::P.encPoint C::ws).map List.length=size P::size P::slots P T := by
    simp [point_len,l,ws]
  rw [roundM,followed _ _ _ _ pick,followed _ _ _ _ (save_run _ _ _ _ _ l₁ dbl),route_run _ _ _ l₂]
  simp [shifted,eval_tuple,eval,ws,registers,shift_word T n hn,C]

theorem add_reduced (P : EC) (hp : 0<P.p) (U B : Pt) (hu : reduced P U) (hb : reduced P B) :
    reduced P (P.add U B) := by
  cases U with
  | none => exact hb
  | some u =>
    cases B with
    | none => exact hu
    | some b =>
      rcases u with ⟨x,y⟩
      rcases b with ⟨v,z⟩
      simp only [DLog.ECParams.add]
      split <;> (try split) <;> simp [reduced,DLog.ECParams.subm,Nat.mod_lt _ hp]

end Foundations.CurveRound
