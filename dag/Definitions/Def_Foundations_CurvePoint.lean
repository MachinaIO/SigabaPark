import Definitions.Def_Foundations_CurveAffine
import Definitions.Def_Foundations_CurveCase

/-! # Complete addition of certified curve points
The input consists of two point encodings in the DLog format. The machine
handles either identity, vertical chords, and doubling at a point of order two.
-/
namespace Foundations.CurvePoint
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot CurveField CurveAffine CurveCase
abbrev Pt := Option (ℕ × ℕ)
def reduced (P : EC) : Pt → Prop
  | none => True
  | some (x,y) => x<P.p ∧ y<P.p
def size (P : EC) := 2*P.width+1
def layout (P : EC) := [size P,size P]
theorem point_len (P : EC) (U : Pt) : (P.encPoint U).length=size P := by
  cases U with
  | none => simp [DLog.ECParams.encPoint,size]
  | some u => rcases u with ⟨x,y⟩;simp [DLog.ECParams.encPoint,DHM.bitsLE_eq_toBits,size];omega

def coords (P : EC) (i : ℕ) (y : Bool) : Expr :=
  let v := if y then Expr.drop (P.width+1) (.reg i) else Expr.take P.width (.drop 1 (.reg i))
  .cat v (.literal (List.replicate (W P.p-P.width) false))

def unpackExpr (P : EC) := tuple [coords P 0 false,coords P 0 true,coords P 1 false,coords P 1 true]
noncomputable def unpackPoints (P : EC) := route (layout P) (unpackExpr P)
theorem pad_word (P : EC) (n : ℕ) (hn : n<P.p) :
    DLog.bitsLE P.width n ++ List.replicate (W P.p-P.width) false=word P.p n := by
  rw [DHM.bitsLE_eq_toBits]
  apply RSATDF.InvModP.word_eq
  · simp only [List.length_append,length_toBits,List.length_replicate]
    change P.width+(W P.p-P.width)=W P.p
    exact Nat.add_sub_of_le (width_le P (by omega))
  · rw [RSATDF.InvModP.val_append_rep]; exact ModArith.toBits_lt_val (hn.trans Nat.lt_log2_self)
theorem unpack_run (P : EC) (x y v z : ℕ) (hx : x<P.p) (hy : y<P.p) (hv : v<P.p) (hz : z<P.p) :
    (unpackPoints P).M.run (encodeTuple [P.encPoint (some (x,y)),P.encPoint (some (v,z))]) =
      PMF.pure (encodeTuple (fields P.p [x,y,v,z])) := by
  rw [unpackPoints,route_run _ _ _ (by simp [layout,point_len])]
  have ln (n) : (DLog.bitsLE P.width n).length=P.width := by simp [DHM.bitsLE_eq_toBits]
  have tk (u v : ℕ) : (DLog.bitsLE P.width u ++ DLog.bitsLE P.width v).take P.width = DLog.bitsLE P.width u :=
    by simpa only [ln] using List.take_append_length (l₁:=DLog.bitsLE P.width u) (l₂:=DLog.bitsLE P.width v)
  have dr (u v : ℕ) : (DLog.bitsLE P.width u ++ DLog.bitsLE P.width v).drop P.width = DLog.bitsLE P.width v :=
    by simpa only [ln] using List.drop_append_length (l₁:=DLog.bitsLE P.width u) (l₂:=DLog.bitsLE P.width v)
  simp [unpackExpr,eval_tuple,coords,eval,DLog.ECParams.encPoint,tk,dr,pad_word P x hx,pad_word P y hy,
    pad_word P v hv,pad_word P z hz,fields]

noncomputable def sameX (P : EC) :=
  chooseBranch (sizes P.p 4) (vertical P.p) (route (sizes P.p 4) (.literal (P.encPoint none))) (tangent P)
noncomputable def affine (P : EC) :=
  let k := sizes P.p 4
  let second := chooseBranch k (less P.p 4 (.r 2) (.r 0)) (chord P) (sameX P)
  chooseBranch k (less P.p 4 (.r 0) (.r 2)) (chord P) second

theorem affine_run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (x y v z : ℕ)
    (hx : x<P.p) (hy : y<P.p) (hv : v<P.p) (hz : z<P.p) :
    (affine P).M.run (encodeTuple (fields P.p [x,y,v,z]))=
      PMF.pure (P.encPoint (P.add (some (x,y)) (some (v,z)))) := by
  let xs := [x,y,v,z]
  have hs : ∀ t∈xs,t<P.p := by simpa [xs] using And.intro hx ⟨hy,hv,hz⟩
  have L : (fields P.p xs).map List.length=sizes P.p 4 := lens _ _
  have fwd : (less P.p 4 (.r 0) (.r 2)).M.run (encodeTuple (fields P.p xs))=PMF.pure [decide (x<v)] :=
    run_less _ (by omega) xs hs _ _ (by simp [Arg.OK,xs]) (by simp [Arg.OK,xs])
  have rev : (less P.p 4 (.r 2) (.r 0)).M.run (encodeTuple (fields P.p xs))=PMF.pure [decide (v<x)] :=
    run_less _ (by omega) xs hs _ _ (by simp [Arg.OK,xs]) (by simp [Arg.OK,xs])
  rw [affine,run_branch _ _ _ _ _ L _ fwd]
  simp only [DLog.ECParams.add,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hv]
  rcases lt_trichotomy x v with h|rfl|h
  · simpa [h,ne_of_lt h] using chord_run P hp ha x y v z hx hy hv hz
  · simp only [lt_irrefl,decide_false,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false]
    rw [run_branch _ _ _ _ _ L _ rev]
    simp only [lt_irrefl,decide_false,Bool.false_eq_true,ite_false]
    rw [sameX,run_branch _ _ _ _ _ L _ (run_vertical P.p (by omega) x y x z hx hy hx hz)]
    by_cases hc : (y+z)%P.p=0
    · simp only [hc,decide_true,ite_true]
      exact (route_run _ _ _ L).trans (by simp [eval])
    · simpa [hc] using tangent_run P hp ha x y x z hx hy hx hz
  · simp only [not_lt.mpr h.le,decide_false,Bool.false_eq_true,ite_false]
    rw [run_branch _ _ _ _ _ L _ rev]
    simpa [h,Ne.symm (ne_of_lt h)] using chord_run P hp ha x y v z hx hy hv hz

def live : Pt → Bool | none => false | some _ => true
theorem tag (P : EC) (U : Pt) : (P.encPoint U).take 1=[live U] := by cases U <;> rfl
noncomputable def addition (P : EC) :=
  let ks := layout P
  let both := ShamirRoot.seq (unpackPoints P) (affine P)
  let left := chooseBranch ks (route ks (.take 1 (.reg 1))) both (route ks (.reg 0))
  chooseBranch ks (route ks (.take 1 (.reg 0))) left (route ks (.reg 1))

theorem addition_run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (U V : Pt) (hu : reduced P U) (hv : reduced P V) :
    (addition P).M.run (encodeTuple [P.encPoint U,P.encPoint V])=PMF.pure (P.encPoint (P.add U V)) := by
  let ws := [P.encPoint U,P.encPoint V]
  have L : ws.map List.length=layout P := by simp [ws,layout,point_len]
  have h₀ : (route (layout P) (.take 1 (.reg 0))).M.run (encodeTuple ws)=PMF.pure [live U] :=
    (route_run _ _ _ L).trans (by simp [ws,eval,tag])
  have h₁ : (route (layout P) (.take 1 (.reg 1))).M.run (encodeTuple ws)=PMF.pure [live V] :=
    (route_run _ _ _ L).trans (by simp [ws,eval,tag])
  rw [addition,run_branch _ _ _ _ _ L _ h₀]
  cases U with
  | none => exact (route_run _ _ _ L).trans (by rfl)
  | some u =>
    simp only [live,ite_true]
    rw [run_branch _ _ _ _ _ L _ h₁]
    cases V with
    | none => exact (route_run _ _ _ L).trans (by rfl)
    | some v =>
      rcases u with ⟨x,y⟩
      rcases v with ⟨v,z⟩
      exact (followed _ _ _ _ (unpack_run P x y v z hu.1 hu.2 hv.1 hv.2)).trans
        (affine_run P hp ha x y v z hu.1 hu.2 hv.1 hv.2)

end Foundations.CurvePoint
