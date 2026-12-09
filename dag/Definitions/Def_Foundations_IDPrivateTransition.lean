import Definitions.Def_Foundations_IDPrivateBank
/-! # Fresh and retired local verifier slots
The local request includes a slot index, the private bank and the raw verifier
request. Finishing requires a canonical zero handle and a live entry. -/
namespace Foundations.IDPrivateTransition
open SigabaNeo Cslib IDHostCircuit IDPrivateBank
abbrev WireB := Wire IDPrivateBank.input
def source (pw vk : W) (j : ℕ) (l : List W) (msg : W) := encodeTuple [pw,vk,unary j,encodeTuple l,msg]
noncomputable def row (s : WireB) := lookup Prod.snd count (s.atField 2) (s.atField 3)
noncomputable def args (op : Bool) (s : WireB) : WireB :=
  if op then tupleW [s.atField 0,s.atField 1,s.atField 4]
  else tupleW [s.atField 0,s.atField 1,(row s).atField 1,(s.atField 4).atField 1]
noncomputable def install (op : Bool) : WireB :=
  let a := IDPrivateBank.input
  let s := (root a).atField 0
  let v := (root a).atField 1
  let idx := s.atField 2
  let b := s.atField 3
  let q := s.atField 4
  let empty := literal a []
  let old := row s
  let idle := tupleW [empty,b]
  let save := fun new => IDBankPatch.patch Prod.snd count idx b new
  if op then
    IDMarkedDispatch.choose old empty
      (tupleW [tupleW [empty,v.atField 0],save (tupleW [literal a [true],v.atField 1])]) idle
  else
    let decision := IDMarkedDispatch.choose v (literal a (encBit true)) (literal a (encBit true)) (literal a (encBit false))
    IDMarkedDispatch.choose (old.atField 0) (literal a [true])
      (IDMarkedDispatch.choose q (tupleW [empty,q.atField 1])
        (tupleW [decision,save (literal a retired)]) idle) idle

theorem selected (s : WireB) (i : Arg) (u : IDPrivateBank.input.D i)
    (pw vk : W) (j : Fin i.2) (l : List W) (msg : W) (eq : s.value i u=source pw vk j l msg) :
    (row s).value i u=l.getD j [] := by
  change IDHostSelect.walk _ _ _=_
  simp only [value_at,eq,source,nth_tuple,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  exact IDHostSelect.framed l j i.2 j.isLt.le
theorem arguments (op : Bool) (i : Arg) (pw vk : W) (j : Fin i.2) (l : List W) (msg : W)
    (fit : (source pw vk j l msg).length ≤ i.1) :
    ((args op (root IDPrivateBank.input)).gate i).M.run (source pw vk j l msg)=PMF.pure
      (if op then encodeTuple [pw,vk,msg] else encodeTuple [pw,vk,nth 1 (l.getD j []),nth 1 msg]) := by
  let u : IDPrivateBank.input.D i := ⟨_,fit⟩
  apply ((args op (root IDPrivateBank.input)).run i u).trans
  apply congrArg PMF.pure
  have h := selected (root IDPrivateBank.input) i u pw vk j l msg rfl
  have eq : (root IDPrivateBank.input).value i u=source pw vk j l msg := rfl
  cases op <;> simp [args,tuple_value,value_at,h,eq,source,nth_tuple,List.getD]

def after (op : Bool) (j : ℕ) (l : List W) (q v : W) :=
  let old := l.getD j []
  if op then
    if old=[] then (encodeTuple [[],nth 0 v],l.set j (live (nth 1 v))) else ([],l)
  else if nth 0 old=[true] then
    if q=encodeTuple [[],nth 1 q] then (encBit (v==encBit true),l.set j retired) else ([],l)
  else ([],l)
def result (a : W × List W) := encodeTuple [a.1,encodeTuple a.2]
theorem installed (op : Bool) (i : Arg) (pw vk : W) (j : Fin i.2) (l : List W) (msg v : W)
    (valid : j.val<l.length) (fit : (encodeTuple [source pw vk j l msg,v]).length ≤ i.1) :
    ((install op).gate i).M.run (encodeTuple [source pw vk j l msg,v])=PMF.pure (result (after op j l msg v)) := by
  let u : IDPrivateBank.input.D i := ⟨_,fit⟩
  apply ((install op).run i u).trans
  apply congrArg PMF.pure
  let s := (root IDPrivateBank.input).atField 0
  have eq : s.value i u=source pw vk j l msg := (value_at ..).trans (nth_tuple _ _)
  have raw : ((root IDPrivateBank.input).atField 1).value i u=v := (value_at ..).trans (nth_tuple _ _)
  have f (k) : (s.atField k).value i u=[pw,vk,unary j,encodeTuple l,msg].getD k [] :=
    (value_at ..).trans (eq ▸ nth_tuple _ _)
  have saved (x : WireB) := IDBankPatch.value Prod.snd count (s.atField 2) (s.atField 3) x i u j l valid (f 2) (f 3)
  have picked := selected s i u pw vk j l msg eq
  change ((install op).value i u)=_
  dsimp only [install]
  simp only [←show s=(root IDPrivateBank.input).atField 0 from rfl]
  cases op <;> simp only [Bool.false_eq_true,ite_true,ite_false,IDMarkedDispatch.choose,Wire.feed,
    tuple_value,List.map_cons,List.map_nil,literal,saved,picked,f,raw,after]
  all_goals simp only [value_at,raw,picked,f,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  all_goals have base : (root IDPrivateBank.input).value i u = encodeTuple [source pw vk j l msg,v] := rfl
  all_goals simp only [eq,base,source,nth_tuple,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  · by_cases h : nth 0 (l[j.val]?.getD [])=[true] <;> simp only [h,ite_false,ite_true,result]
    by_cases k : msg=encodeTuple [[],nth 1 msg] <;> first | rw [if_pos k,if_pos k] | rw [if_neg k,if_neg k]
    by_cases b : v=encBit true
    · simp [b]
    · simp [b,beq_eq_false_iff_ne.mpr b]
  · by_cases h : (l[j.val]?.getD [])=[] <;> simp only [h,ite_true,ite_false,result,live]
end Foundations.IDPrivateTransition
