import Definitions.Def_Foundations_IDNominationScan
/-! # Two-pass nomination from a terminal register word
The scanner first selects a winning slot in bank order, then identifies the
first matching challenge in arrival order. Both passes re-enter a single
transition machine and are bounded for arbitrary serialized inputs. -/
namespace Foundations.IDChronologicalNomination
open SigabaNeo Cslib IDHostCircuit IDNominationScan MerkleBounds
def start (todo key : W) : Cursor := ⟨todo,[],key,[]⟩
def room (N r : ℕ) := 16*(N+r+2)
private theorem headFit : ∀ w : W,(Turing.MultiTapeTM.unframe w).length≤w.length
  | true::b::xs => by have := headFit xs;simp only [Turing.MultiTapeTM.unframe,List.length_cons];omega
  | [] | [true] | false::_ => by simp [Turing.MultiTapeTM.unframe]
private theorem sizes (b : Bool) (xs key : W) (r : ℕ) (j : ℕ) (hj : j≤r) :
    let s := (step b)^[j] (start xs key)
    s.todo.length≤xs.length ∧ s.pos.length=j ∧ s.key=key ∧ s.hit.length≤xs.length+2*r+1 := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    obtain ⟨todo,pos,k,hit⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    dsimp only at *
    let s := (step b)^[j] (start xs key)
    change (Turing.MultiTapeTM.dropFrame s.todo).length≤_ ∧ (s.pos++[true]).length=_ ∧ s.key=key ∧ _
    refine ⟨(HashSignS.length_dropFrame_le _).trans todo,by simp [s,pos],k,?_⟩
    change (if s.hit=[] then _ else s.hit).length≤_
    split
    · change List.length (if b then (if nth 0 s.todo=s.key ∧ s.todo≠[] then encodeTuple [s.pos] else []) else if nth 3 (nth 0 s.todo)=[] then [] else nth 0 s.todo)≤_;split
      · split <;> simp [GGM.length_encodeTuple',s,pos] <;> omega
      · split
        · simp
        · exact (headFit s.todo).trans (todo.trans (by omega))
    · exact hit
theorem enough (b : Bool) (xs key : W) (N r : ℕ) (hx : xs.length≤N) (hk : key.length≤N) :
    ∀ j≤r,(word ((step b)^[j] (start xs key))).length≤room N r := by
  intro j hj
  obtain ⟨a,c,d,e⟩ := sizes b xs key r j hj
  simp [word,GGM.length_encodeTuple',room,d,c];omega
def result (b : Bool) (xs key : W) (r : ℕ) := ((step b)^[r] (start xs key)).hit
noncomputable def scan (b : Bool) (xs key : Wire IDRequestRoute.input) : Wire IDRequestRoute.input :=
  let nil := literal IDRequestRoute.input []
  let u := tupleW [xs,nil,key,nil]
  let bound := fun i => room ((xs.gate i).bound+(key.gate i).bound) i.r
  let out := u.feed (fun i => ⟨pass b (bound i) i.r,_,le_rfl⟩)
    (fun i v => word ((step b)^[i.r] (start (xs.value i v) (key.value i v)))) (by
      intro i v
      have uv : u.value i v=word (start (xs.value i v) (key.value i v)) := by
        simp only [u,tuple_value,List.map_cons,List.map_nil,word,start];rfl
      rw [uv]
      apply execution
      apply enough
      · exact (xs.fits ..).trans (Nat.le_add_right ..)
      · exact (key.fits ..).trans (Nat.le_add_left ..)) (by
      obtain ⟨K,d,H⟩ := IDNominationScan.uniform b
      have h : Poly IDRequestRoute.size bound := (const 16).mul ((((xs.cost.add key.cost).add IDRequestRoute.pr).add (const 2)))
      exact ((const K).mul (((h.add IDRequestRoute.pr).add (const 1)).pow d)).of_le fun i => H ..)
  out.atField 1
theorem scan_value (b : Bool) (xs key : Wire IDRequestRoute.input) (i : IDRequestRoute.Arg) (v : IDRequestRoute.input.D i) :
    (scan b xs key).value i v=result b (xs.value i v) (key.value i v) i.r := by
  unfold scan
  rw [value_at]
  change nth 1 (word _)=_
  rw [word,nth_tuple];rfl
noncomputable def nominate : Wire IDRequestRoute.input :=
  let x := root IDRequestRoute.input
  let nil := literal IDRequestRoute.input []
  let row := scan false (x.atField 1) nil
  let key := tupleW [row.atField 1,row.atField 2]
  let idx := scan true (x.atField 3) key
  IDMarkedDispatch.choose row nil nil (IDMarkedDispatch.choose idx nil nil (tupleW [idx.atField 0,(row.atField 3).atField 0]))
def value (w : W) (r : ℕ) :=
  let row := result false (nth 1 w) [] r
  let idx := result true (nth 3 w) (encodeTuple [nth 1 row,nth 2 row]) r
  if row=[] then [] else if idx=[] then [] else encodeTuple [nth 0 idx,nth 0 (nth 3 row)]
theorem law (i : IDRequestRoute.Arg) (w : W) (hw : w.length≤ i.N) :
    (nominate.gate i).M.run w=PMF.pure (value w i.r) := by
  let v : IDRequestRoute.input.D i := ⟨w,hw⟩
  have h := nominate.run i v
  change (nominate.gate i).M.run w=PMF.pure (nominate.value i v) at h
  rw [h];apply congrArg PMF.pure
  have rootV : (root IDRequestRoute.input).value i v=w := rfl
  change (if _=[] then [] else if _=[] then [] else (tupleW _).value i v)=_
  simp only [scan_value,value_at,tuple_value,List.map_cons,List.map_nil,rootV,value]
  rfl
end Foundations.IDChronologicalNomination
