import Definitions.Def_Foundations_ThresholdSpanReverseOperand
import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_ThresholdSpanSolverStep
/-! Reverse substitution with one fixed-pivot arithmetic machine, including
propagation of a zero-coefficient equation with a nonzero right-hand side. -/
namespace Foundations.ThresholdSpanDynamicRestore
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape Cslib CurveField ShamirRoot
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter GlueP
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanEliminate ThresholdSpanReverseStack ThresholdSpanReverseOperand
open ThresholdSpanDynamicPass (datum)
variable {n q : ℕ} [Fact q.Prime]

def join : List Writer → Writer
  | [] => lit []
  | a::as => cat a (join as)
theorem join_value (as : List Writer) (e : Env) :
    (join as).value e=(as.map (fun a => a.value e)).flatten := by
  induction as <;> simp_all [join,cat,lit]
def keepFlag : ℕ → ℕ → Writer
  | 0,_ => field 1 4
  | k+1,off => test 3 off (lit [false]) (keepFlag k (off+1))
theorem flag_value (e : Env) (xs tail : Word) (off : ℕ) (h : (e 3).drop off=xs++tail) :
    (keepFlag xs.length off).value e=if true∈xs then [false] else (field 1 4).value e := by
  induction xs generalizing off with
  | nil => simp [keepFlag]
  | cons x xs ih =>
    have rest : (e 3).drop (off+1)=xs++tail := by rw [←List.drop_drop,h];rfl
    have bit : hd ((e 3).drop off)=x := by rw [h];rfl
    cases x <;> simp [keepFlag,test,lit,bit,ih _ rest]

def pre (q : ℕ) (j : Option (Fin n)) :=
  let w := W q
  let mask := join (List.ofFn fun i : Fin n => if j=some i then lit (word q 0) else datum w 1 i)
  let a := cat (j.elim (lit (word q 1)) (datum w 1)) mask
  let u := cat (j.elim (lit (word q 0)) (datum w 2)) (field (w*n) 2)
  tuple [tuple [a,u,field w 3],field (w*n) 1,field w 3,field 1 4]
def post (q : ℕ) (j : Option (Fin n)) :=
  let w := W q
  let flag := j.elim (keepFlag w 0) (fun _ => field 1 4)
  tuple [flag,join (List.ofFn fun i : Fin n => datum w 2 (if j=some i then (0 : Fin (n+1)) else i.succ))]
def selector (w : ℕ) (f : Option (Fin n) → Writer) :=
  ThresholdSpanPivotWriter.choose w (fun j => f (some j)) (f none) (List.finRange n)
noncomputable def machine (q n : ℕ) [Fact q.Prime] :=
  carry (route (RSAHashStages.bytes [W q*n,W q*n,W q,1]) [1,2,3,4] (selector (W q) (pre q (n:=n))))
    (fun _ => ThresholdSpanRestoreTape.machine q (0 : Fin (n+1)))
    (fun D => route D [2,1,3,4] (selector (W q) (post q (n:=n))))
def resultFlag (r : Row (ZMod q) n) (ok : Bool) :=
  (pivot r).elim (if r.2=0 then ok else false) (fun _ => ok)
def resultVec (r : Row (ZMod q) n) (x : Fin n → ZMod q) :=
  (pivot r).elim x (fun j => restore x (r,j))
theorem selector_value (r : Row (ZMod q) n) (e : Env) (c : e 1=pack (W q) r.1)
    (f : Option (Fin n) → Writer) : (selector (W q) f).value e=(f (pivot r)).value e := by
  have hw : q≤2^(W q) := by have := Nat.lt_size_self q;change q≤2^(q.size+1);rw [pow_succ];omega
  apply (ThresholdSpanPivotWriter.choose_value _ hw r e c _ _ _).trans
  change ((pivot r).elim (f none) (fun j => f (some j))).value e=_
  cases pivot r <;> rfl

theorem pre_value (r : Row (ZMod q) n) (x : Fin n → ZMod q) (ok : Bool) (j : Option (Fin n)) (e : Env)
    (hc : e 1=pack (W q) r.1) (hx : e 2=pack (W q) x) (hr : e 3=word q r.2.val) (hf : e 4=[ok]) :
    (pre q j).value e=encodeTuple [encodeTuple [pack (W q) (coeff r j),pack (W q) (vec x j),word q r.2.val],
      pack (W q) r.1,word q r.2.val,[ok]] := by
  have masked (i : Fin n) : ((if j=some i then lit (word q 0) else datum (W q) 1 i) : Writer).value e=
      toBits (W q) ((if j=some i then 0 else r.1 i) : ZMod q).val := by
    split <;> simp [lit,datum,slice,hc,ThresholdGSFlatVector.slice,word,AdditivePad.word, *]
  simp only [pre,value_tuple,List.map_cons,List.map_nil,cat,join_value,List.map_ofFn,Function.comp_def,masked]
  have cons (a : ZMod q) (f : Fin n → ZMod q) : pack (W q) (Fin.cons a f)=word q a.val++pack (W q) f := by
    rw [pack,List.ofFn_succ];rfl
  simp only [coeff,vec,cons]
  cases j <;> simp [field,datum,slice,lit,hc,hx,hr,hf,ThresholdGSFlatVector.slice,word,AdditivePad.word,
    List.take_of_length_le,ZMod.val_one] <;> rfl

theorem post_value (r : Row (ZMod q) n) (z : Fin (n+1) → ZMod q) (ok : Bool) (e : Env)
    (hz : e 2=pack (W q) z) (hr : e 3=word q r.2.val) (hf : e 4=[ok]) :
    (post q (pivot r)).value e=ThresholdSpanSolverStep.output (resultFlag r ok) (extract (pivot r) z) := by
  have hw : q≤2^(W q) := by have := Nat.lt_size_self q;change q≤2^(q.size+1);rw [pow_succ];omega
  have flag := flag_value e (word q r.2.val) [] 0 (by simpa using hr)
  simp [hr,hf,word,AdditivePad.word,field,slice,ThresholdSpanPivotSearch.nonzero _ hw] at flag
  have one (j : Option (Fin n)) (i : Fin n) :
      (datum (W q) 2 (if j=some i then (0 : Fin (n+1)) else i.succ)).value e=toBits (W q) (extract j z i).val := by
    unfold datum slice
    dsimp only
    rw [hz,ThresholdGSFlatVector.slice]
    split <;> simp [extract, *]
  simp only [post,value_tuple,List.map_cons,List.map_nil,join_value,List.map_ofFn,Function.comp_def,one,
    ThresholdSpanSolverStep.output,pack,resultFlag]
  cases pivot r <;> simp [flag,field,slice,hf]
  split <;> simp_all
theorem run (r : Row (ZMod q) n) (x : Fin n → ZMod q) (ok : Bool) :
    (machine q n).M.run (encodeTuple [pack (W q) r.1,pack (W q) x,word q r.2.val,[ok]])=
    PMF.pure (ThresholdSpanSolverStep.output (resultFlag r ok) (resultVec r x)) := by
  let fs := [pack (W q) r.1,pack (W q) x,word q r.2.val,[ok]]
  let p := pivot r
  let arg := encodeTuple [pack (W q) (coeff r p),pack (W q) (vec x p),word q r.2.val]
  let tail := [pack (W q) r.1,word q r.2.val,[ok]]
  let z := restore (vec x p) ((coeff r p,r.2),0)
  unfold machine
  apply pure_carry _ _ _ _ arg (pack (W q) z) tail
  · rw [route_run _ _ fs _ (by unfold Reserved;decide) (by decide) (by decide) rfl
      (by simp [fs,RSAHashStages.enc_len,word,AdditivePad.word])]
    apply congrArg PMF.pure
    rw [selector_value r]
    apply pre_value <;> rfl
    rfl
  · intro _
    exact ThresholdSpanRestoreTape.run (coeff r p,r.2) (vec x p) 0 (nonzero r)
  · intro h
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
    apply congrArg PMF.pure
    rw [selector_value r _ (by rfl),post_value r z ok _ rfl rfl rfl]
    exact congrArg (ThresholdSpanSolverStep.output (resultFlag r ok)) (restored r x p)
end Foundations.ThresholdSpanDynamicRestore
