import Definitions.Def_Foundations_BonehBoyenPuncturedTape
import Definitions.Def_Foundations_CurveRepeat

/-! Runtime scalar coefficients and encoded source points occupy two fixed-width
streams. A clocked loop rotates both streams and accumulates their dot product.
The finite control stores a single scalar multiply-and-add machine. -/
namespace Foundations.BonehBoyen.PowerAccumulator
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot RSAHashWires RSAHashStages PuncturedPoints
abbrev Row (P : CP) := F P × F P
def sw (P : CP) := P.val.q.log2+1
def pw (P : CP) := CurvePoint.size P.val.curve
def coeff (P : CP) (z : Row P) := PuncturedTape.word P z.1
def point (P : CP) (z : Row P) := P.val.g1 z.2.val
def sizes (P : CP) (n : ℕ) := [pw P,n*sw P,n*pw P]
def regs (P : CP) (u : F P) (xs : List (Row P)) :=
  [P.val.g1 u.val,xs.flatMap (coeff P),xs.flatMap (point P)]
def total (P : CP) (xs : List (Row P)) := (xs.map fun z => z.1*z.2).sum
private theorem scalarLen (P : CP) (x : Row P) : (coeff P x).length=sw P := by simp [coeff,PuncturedTape.word,sw]
private theorem pointLen (P : CP) (x : Row P) : (point P x).length=pw P := CurvePoint.point_len ..
private theorem stream {α : Type} (f : α → Word) (k : ℕ) (h : ∀ a,(f a).length=k) (xs : List α) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]
theorem lens (P : CP) (u : F P) (xs : List (Row P)) : (regs P u xs).map List.length=sizes P xs.length := by
  simp [regs,sizes,stream _ _ (scalarLen P),stream _ _ (pointLen P),show (P.val.g1 u.val).length=pw P from CurvePoint.point_len ..]
def args (P : CP) := tuple [.take (sw P) (.reg 1),.take (pw P) (.reg 2),.reg 0]
def rotate (k i : ℕ) : Expr := .cat (.drop k (.reg i)) (.take k (.reg i))
def saveArgs (P : CP) := tuple [.reg 0,rotate (sw P) 2,rotate (pw P) 3]
noncomputable def stepM (P : CP) (n : ℕ) :=
  ShamirRoot.seq (save (sizes P n) (args P) (CurveScalar.machine P.val.curve P.val.q.log2))
    (route (pw P::sizes P n) (saveArgs P))
private theorem cut (x y : Word) (k : ℕ) (h : x.length=k) :
    (x++y).take k=x ∧ (x++y).drop k=y := by subst k;simp

theorem step (P : CP) (u : F P) (x : Row P) (xs : List (Row P)) :
    (stepM P (xs.length+1)).M.run (encodeTuple (regs P u (x::xs)))=
      PMF.pure (encodeTuple (regs P (u+x.1*x.2) (xs++[x]))) := by
  let ws := regs P u (x::xs)
  have h := lens P u (x::xs)
  have c := cut (coeff P x) (xs.flatMap (coeff P)) _ (scalarLen P x)
  have g := cut (point P x) (xs.flatMap (point P)) _ (pointLen P x)
  have prep : eval id (encodeTuple ws) ws (args P)=encodeTuple [coeff P x,point P x,P.val.g1 u.val] := by
    simp [args,eval_tuple,ws,regs,eval,c.1,g.1]
  have one := save_run _ (args P) _ ws _ h (prep ▸ (clock P x.1 x.2 u).2)
  have len : (P.val.g1 (u+x.1*x.2).val).length=pw P := CurvePoint.point_len ..
  apply (followed _ _ _ _ one).trans
  rw [route_run _ _ _ (by simp only [ws,List.map_cons,len,h,List.length_cons])]
  simp [saveArgs,rotate,eval_tuple,eval,ws,regs,c.1,c.2,g.1,g.2,List.flatMap_append]

structure State (P : CP) (n : ℕ) where
  acc : F P
  rows : List (Row P)
  count : rows.length=n+1
def next (P : CP) (n : ℕ) (s : State P n) : State P n :=
  match s with
  | ⟨_,[],bad⟩ => False.elim (by simp at bad)
  | ⟨u,x::xs,h⟩ => ⟨u+x.1*x.2,xs++[x],by simpa using h⟩
def wire (P : CP) (n : ℕ) (s : State P n) := encodeTuple (regs P s.acc s.rows)
noncomputable def loop (P : CP) (n : ℕ) :=
  CurveRepeat.repeatStage (stepM P (n+1)) (bytes (sizes P (n+1))) (n+1)
noncomputable def machine (P : CP) (n : ℕ) :=
  ShamirRoot.seq (loop P n) (route (sizes P (n+1)) (.reg 0))

private theorem prefix_sum (P : CP) (n : ℕ) (xs ys : List (Row P)) (u : F P) (len : (xs++ys).length=n+1) :
    (CurveRepeat.advance (next P n) xs.length ⟨u,xs++ys,len⟩).acc=u+total P xs := by
  induction xs generalizing u ys with
  | nil => simp [CurveRepeat.advance,total]
  | cons x xs ih =>
    change (CurveRepeat.advance (next P n) xs.length ⟨u+x.1*x.2,(xs++ys)++[x],_⟩).acc=_
    have len' : (xs++(ys++[x])).length=n+1 := by simp at len ⊢;omega
    have e := ih (ys++[x]) (u+x.1*x.2) len'
    simpa [List.append_assoc,total,add_assoc] using e

theorem run (P : CP) (n : ℕ) (u : F P) (xs : List (Row P)) (len : xs.length=n+1) :
    (machine P n).M.run (encodeTuple [encodeTuple (regs P u xs)])=PMF.pure (P.val.g1 (u+total P xs).val) := by
  let s : State P n := ⟨u,xs,len⟩
  let z := CurveRepeat.advance (next P n) (n+1) s
  have h := CurveRepeat.run_repeat (stepM P (n+1)) _ (n+1) (wire P n) (next P n)
    (by intro v;rw [wire,enc_len,lens,v.count])
    (by rintro ⟨y,ys,hy⟩;cases ys with
        | nil => simp at hy
        | cons b bs => rw [←hy];exact step P y b bs) s
  have last := route_run (sizes P (n+1)) (.reg 0) (regs P z.acc z.rows) (by rw [lens,z.count])
  have final : z.acc=u+total P xs := by simpa [z,s,←len] using prefix_sum P n xs [] u (by simpa using len)
  apply (followed _ _ _ _ h).trans
  exact last.trans (congrArg PMF.pure (congrArg (fun a : F P => P.val.g1 a.val) final))
end Foundations.BonehBoyen.PowerAccumulator
