import Definitions.Def_Foundations_CurveField
import Definitions.Def_Foundations_Impl_RSAHashUnitBranch

/-! # Compiled affine chord and tangent formulas
Both programs operate on four reduced coordinates in the prime field and
return an unframed point in the public DLog point encoding. The numerator,
denominator, inverse and result coordinates are all computed on runtime data.
-/
namespace Foundations.CurveAffine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashWires RSAHashStages CurveField
abbrev EC := DLog.ECParams

theorem width_le (P : EC) (hp : 0<P.p) : P.width≤W P.p := by
  have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : P.p≠0))
  change P.p.log2+1≤P.p.size+1
  omega

noncomputable def emit (P : EC) (code : List Instr) (n : ℕ) (e : Expr) :=
  ShamirRoot.seq (compile P.p code n) (route (sizes P.p (code.length+n)) e)
theorem execute_len (p : ℕ) (code : List Instr) (xs : List ℕ) :
    (execute p code xs).length=code.length+xs.length := by
  induction code generalizing xs with
  | nil => simp [execute]
  | cons i is ih => simp [execute,ih];omega
theorem emit_run (P : EC) (hp : 1<P.p) (code : List Instr) (xs : List ℕ)
    (hw : Valid code xs.length) (hs : ∀ x∈xs,x<P.p) (e : Expr) :
    let rs := fields P.p (execute P.p code xs)
    (emit P code xs.length e).M.run (encodeTuple (fields P.p xs)) =
      PMF.pure (eval id (encodeTuple rs) rs e) := by
  rw [emit,followed _ _ _ _ (law _ hp _ _ hw hs)]
  exact route_run _ _ _ (by rw [lens,execute_len])

def pairExpr (P : EC) (i j : ℕ) : Expr :=
  .cat (.literal [true]) (.cat (.take P.width (.reg i)) (.take P.width (.reg j)))

def chordCode (P : EC) : List Instr := [
  ⟨.minus,(.r 1),(.r 3)⟩,
  ⟨.minus,(.r 1),(.r 3)⟩,
  ⟨.fermat,(.r 0),(.c 0)⟩,
  ⟨.times,(.r 2),(.r 0)⟩,
  ⟨.times,(.r 0),(.r 0)⟩,
  ⟨.minus,(.r 0),(.r 5)⟩,
  ⟨.minus,(.r 0),(.r 8)⟩,
  ⟨.minus,(.r 7),(.r 0)⟩,
  ⟨.times,(.r 4),(.r 0)⟩,
  ⟨.minus,(.r 0),(.r 10)⟩]
noncomputable def chord (P : EC) := emit P (chordCode P) 4 (pairExpr P 3 0)
theorem chord_run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (x y v z : ℕ)
    (hx : x<P.p) (hy : y<P.p) (hv : v<P.p) (hz : z<P.p) :
    let p := P.p
    let sub := DLog.ECParams.subm p
    let slope := sub y z * DLog.ECParams.invm p (sub x v)%p
    let X := sub (sub (slope*slope) x) v
    (chord P).M.run (encodeTuple (fields p [x,y,v,z])) =
      PMF.pure (P.encPoint (some (X,sub (slope*sub x X) y))) := by
  have hw : Valid (chordCode P) 4 := by simp [chordCode,Valid,Instr.OK,Arg.OK]
  have hs : ∀ t∈[x,y,v,z],t<P.p := by simpa using And.intro hx ⟨hy,hv,hz⟩
  have ht (n) : (word P.p n).take P.width = toBits P.width n :=
    ModArith.take_toBits _ _ _ (width_le P (by omega))
  dsimp only
  apply (emit_run P (by omega) (chordCode P) [x,y,v,z] hw hs (pairExpr P 3 0)).trans
  have plus (p a b : ℕ) : Op.plus.get p a b=(a+b)%p := rfl
  have minus (p a b : ℕ) : Op.minus.get p a b=DLog.ECParams.subm p a b := rfl
  have times (p a b : ℕ) : Op.times.get p a b=a*b%p := rfl
  have inv (p a b : ℕ) : Op.fermat.get p a b=DLog.ECParams.invm p a := rfl
  simp only [chordCode,execute,Instr.value,plus,minus,times,inv,Arg.get_r,Arg.get_c,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,fields,List.map_cons,List.map_nil,pairExpr,eval,List.map_id_fun,id_eq,
    DLog.ECParams.encPoint,DHM.bitsLE_eq_toBits,ht,List.cons_append,List.nil_append]
  simp [DLog.ECParams.subm,Nat.mod_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt (show 2<P.p by omega)]

def tangentCode (P : EC) : List Instr := [
  ⟨.times,(.c 3),(.r 0)⟩,
  ⟨.times,(.r 0),(.r 1)⟩,
  ⟨.plus,(.r 0),(.c P.a)⟩,
  ⟨.times,(.c 2),(.r 4)⟩,
  ⟨.fermat,(.r 0),(.c 0)⟩,
  ⟨.times,(.r 2),(.r 0)⟩,
  ⟨.times,(.r 0),(.r 0)⟩,
  ⟨.times,(.c 2),(.r 7)⟩,
  ⟨.minus,(.r 1),(.r 0)⟩,
  ⟨.minus,(.r 9),(.r 0)⟩,
  ⟨.times,(.r 4),(.r 0)⟩,
  ⟨.minus,(.r 0),(.r 12)⟩]
noncomputable def tangent (P : EC) := emit P (tangentCode P) 4 (pairExpr P 3 0)
theorem tangent_run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (x y v z : ℕ)
    (hx : x<P.p) (hy : y<P.p) (hv : v<P.p) (hz : z<P.p) :
    let p := P.p
    let sub := DLog.ECParams.subm p
    let slope := (3*x*x+P.a)%p*DLog.ECParams.invm p (2*y%p)%p
    let X := sub (slope*slope) (2*x)
    (tangent P).M.run (encodeTuple (fields p [x,y,v,z])) =
      PMF.pure (P.encPoint (some (X,sub (slope*sub x X) y))) := by
  have hw : Valid (tangentCode P) 4 := by simp [tangentCode,Valid,Instr.OK,Arg.OK]
  have hs : ∀ t∈[x,y,v,z],t<P.p := by simpa using And.intro hx ⟨hy,hv,hz⟩
  have ht (n) : (word P.p n).take P.width = toBits P.width n :=
    ModArith.take_toBits _ _ _ (width_le P (by omega))
  dsimp only
  apply (emit_run P (by omega) (tangentCode P) [x,y,v,z] hw hs (pairExpr P 3 0)).trans
  have plus (p a b : ℕ) : Op.plus.get p a b=(a+b)%p := rfl
  have minus (p a b : ℕ) : Op.minus.get p a b=DLog.ECParams.subm p a b := rfl
  have times (p a b : ℕ) : Op.times.get p a b=a*b%p := rfl
  have inv (p a b : ℕ) : Op.fermat.get p a b=DLog.ECParams.invm p a := rfl
  simp only [tangentCode,execute,Instr.value,plus,minus,times,inv,Arg.get_r,Arg.get_c,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,fields,List.map_cons,List.map_nil,pairExpr,eval,List.map_id_fun,id_eq,
    DLog.ECParams.encPoint,DHM.bitsLE_eq_toBits,ht,List.cons_append,List.nil_append]
  simp [DLog.ECParams.subm,Nat.mod_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt (show 2<P.p by omega)]

end Foundations.CurveAffine
