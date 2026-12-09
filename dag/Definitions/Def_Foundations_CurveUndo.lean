import Definitions.Def_Foundations_CurveAnswer
import Definitions.Def_Foundations_CurveShift
import Definitions.Def_Foundations_CurveRemainder

/-! # Subtracting an arbitrary-width elliptic-curve randomization scalar -/
namespace Foundations.CurveUndo
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot CurveAffine CurvePoint CurveAnswer
def ks (P : EC) (T : ℕ) := [CurveAnswer.width P.q,size P,T]
def divWidth (P : EC) (T : ℕ) := T+AdditivePad.width P.q
def wide (a : Expr) (n : ℕ) := a.cat (.literal (List.replicate n false))
def remArg (P : EC) (T : ℕ) : Expr :=
  .cat (wide (.reg 2) (AdditivePad.width P.q)) (.literal (toBits (divWidth P T) P.q))
def subArg (P : EC) : Expr :=
  .cat (.take (AdditivePad.width P.q) (.reg 0))
    (wide (.reg 1) (AdditivePad.width P.q-CurveAnswer.width P.q))
noncomputable def remStage (D : ℕ) : Stage := ⟨CurveRemainder.remainder D,_,CurveRemainder.cost D⟩
noncomputable def undo (P : EC) (T : ℕ) :=
  let D := divWidth P T
  let F := AdditivePad.width P.q
  ShamirRoot.seq (save (ks P T) (remArg P T) (remStage D))
    (ShamirRoot.seq (route (ShamirQuotient.K D::ks P T) (subArg P))
      (ShamirRoot.seq (CurveField.pad P.q true) (routeN F [] (.take (CurveAnswer.width P.q) .input))))
theorem undo_run (P : EC) [NeZero P.q] (hq : 1<P.q) (T n : ℕ) (x s : Word) (hl : x.length=size P)
    (hs : s.length=T) (hn : n<P.q) : (undo P T).M.run (encodeTuple [toBits (CurveAnswer.width P.q) n,x,s]) =
      PMF.pure (toBits (CurveAnswer.width P.q) ((n:ZMod P.q)-(val s : ZMod P.q)).val) := by
  let D := divWidth P T
  let F := AdditivePad.width P.q
  let w := CurveAnswer.width P.q
  let ws := [toBits w n,x,s]
  have l : ws.map List.length=ks P T := by simp [ws,ks,hs,hl,w]
  have hF : w≤F := by
    have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : P.q≠0))
    change P.q.log2+1≤P.q.size+1;omega
  have hD : P.q<2^D := (Nat.lt_size_self P.q).trans_le (Nat.pow_le_pow_right (by decide) (by
    dsimp [D,divWidth,AdditivePad.width];omega))
  have hval : val s<2^D := (val_lt s).trans_le (Nat.pow_le_pow_right (by decide) (by
    rw [hs];dsimp [D,divWidth];omega))
  have padded : s++List.replicate F false=toBits D (val s) :=
    RSATDF.InvModP.word_eq (by simp [D,F,divWidth,hs]) (RSATDF.InvModP.val_append_rep _ _)
  let r := val s%P.q
  have remLaw := CurveRemainder.run_machine D (val s) P.q hval hD (by omega)
  have ar : eval id (encodeTuple ws) ws (remArg P T) = toBits D (val s) ++ toBits D P.q := by
    simpa only [remArg,wide,eval,ws,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      List.map_id_fun,id_eq] using congrArg (· ++ toBits D P.q) padded
  have rem := save_run (ks P T) (remArg P T) (remStage D) ws (toBits (ShamirQuotient.K D) r) l (ar ▸ remLaw)
  have l' : (toBits (ShamirQuotient.K D) r::ws).map List.length=ShamirQuotient.K D::ks P T := by simp [l]
  have padn : toBits w n++List.replicate (F-w) false=AdditivePad.word P.q n :=
    RSATDF.InvModP.word_eq (by simp only [List.length_append,length_toBits,List.length_replicate]; exact Nat.add_sub_of_le hF)
      (by rw [RSATDF.InvModP.val_append_rep];exact ModArith.toBits_lt_val (hn.trans Nat.lt_log2_self))
  have htake : (toBits (ShamirQuotient.K D) r).take F=AdditivePad.word P.q r :=
    ModArith.take_toBits _ _ _ (by unfold ShamirQuotient.K;dsimp [D,divWidth,F];omega)
  have fmt : eval id (encodeTuple (toBits (ShamirQuotient.K D) r::ws)) (toBits (ShamirQuotient.K D) r::ws) (subArg P)=
      AdditivePad.word P.q r ++ AdditivePad.word P.q n := by
    simp only [subArg,wide,eval,ws,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.map_id_fun,id_eq]
    exact congrArg₂ List.append htake padn
  have hr : r<P.q := Nat.mod_lt _ (by omega)
  have sub := AdditivePad.run_machine P.q (by omega) true r n hr hn
  have hx : (r*AdditivePad.multiplier P.q true+n)%P.q=((n:ZMod P.q)-(val s : ZMod P.q)).val := by
    rw [AdditivePad.multiplier,if_pos rfl,CurveField.minus_value P.q n r hq hn hr]
    have hc := congrArg ZMod.val (CurveModel.cast_sub P.q n r (by omega))
    simpa [DLog.ECParams.subm,r,ZMod.val_natCast,ZMod.natCast_mod] using hc
  rw [hx] at sub
  let d := ((n:ZMod P.q)-(val s : ZMod P.q)).val
  have clip : (routeN F [] (.take w .input)).M.run (AdditivePad.word P.q d)=PMF.pure (toBits w d) := by
    rw [routeN,routing _ _ _ _ (by simp [AdditivePad.word,F]),eval];exact congrArg PMF.pure (ModArith.take_toBits w F d hF)
  have rout := (route_run _ _ _ l').trans (congrArg PMF.pure fmt)
  exact (followed _ _ _ _ rem).trans ((followed _ _ _ _ rout).trans ((followed _ _ _ _ sub).trans clip))
end Foundations.CurveUndo
