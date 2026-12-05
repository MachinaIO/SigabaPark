import Definitions.Def_Foundations_IDSlotDecode
import Definitions.Def_Foundations_IDNormalQueries
/-! # External requests of the four-channel normalized and marked clients
Zero fields mean that the caller handles the request locally. One field is
the exact external payload. The channel is the statically compiled port. -/
namespace Foundations.IDRequestRoute
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit MerkleBounds
open IDNormalSlot (Slot)
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM
structure Arg where
  N : ℕ
  r : ℕ
def size (i : Arg) := i.N+i.r
def input : Input Arg size where
  D := fun i => {w : W // w.length ≤ i.N}
  word := fun _ x => x.val
  cap := Arg.N
  fits := fun _ x => x.property
  poly := linear (by intro i;unfold size;omega)
theorem pr : Poly size Arg.r := linear (by intro i;unfold size;omega)
def slot {h : ℕ} : Slot h → W
  | .unused => []
  | .pending t c => encodeTuple [[true],t,List.ofFn c]
  | .closed t c z => encodeTuple [[false],t,List.ofFn c,z.elim [] fun w => encodeTuple [w]]
def packet {r h : ℕ} (q : W) (active : Bool) (tag : W) (slots : Fin r → Slot h) :=
  encodeTuple [q,[active],tag,encodeTuple (List.ofFn fun j => slot (slots j))]
noncomputable def route (marked : Bool) (ch : Fin 4) : Wire input :=
  let raw := root input
  let q := raw.atField 0
  let phase := raw.atField 1
  let tag := raw.atField 2
  let bank := raw.atField 3
  let none := literal input []
  let yes := literal input [true]
  let branch := IDMarkedDispatch.choose
  let send := tupleW [q]
  if ch=0 then branch phase yes none send
  else if ch=1 then if marked then send else none
  else
    let localSlot := lookup Arg.r pr (q.atField 0) bank
    let msg := tupleW [q.atField 1]
    let valid := IDSlotDecode.decode Arg.r pr q
    let openSlot := branch valid none none (branch localSlot none msg none)
    let call := if marked then IDMarkedDispatch.gate q tag else if ch=2 then openSlot else none
    branch phase yes call none
noncomputable def target {r h : ℕ} (marked : Bool) (ch : Fin 4) (q : W) (active : Bool)
    (tag : W) (ss : Fin r → Slot h) : Option W :=
  if ch=0 then if active then none else some q
  else if ch=1 then if marked then some q else none
  else if active then do
    let (j,m) ← IDRepeatedHost.readSlot (r:=r) q
    if marked then if tag=unary j then some m else none
    else if ch=2 then match ss j with | .unused => some m | _ => none else none
  else none
def optionWord (v : Option W) := v.elim [] fun w => encodeTuple [w]
theorem point {r h : ℕ} (q : W) (ss : Fin r → Slot h) (j : Fin r) (m : W)
    (ok : IDRepeatedHost.readSlot q=some (j,m)) :
    IDHostSelect.walk r (nth 0 q) (encodeTuple (List.ofFn fun i => slot (ss i)))=slot (ss j) := by
  rw [(IDMarkedDispatch.read_iff ..).mp ok];simp [nth_tuple,List.getD,IDHostSelect.framed _ _ _ j.isLt.le,j.isLt]
private theorem raw_value (i : Arg) (w : W) (hw : w.length ≤ i.N) (k : ℕ) :
    ((root input).atField k).value i ⟨w,hw⟩=nth k w := value_at .. 
private theorem sel {a b c d : Wire input} (i : Arg) (x : input.D i) :
    (IDMarkedDispatch.choose a b c d).value i x=(if a.value i x=b.value i x then c.value i x else d.value i x) := rfl
private theorem pureInj {u v : W} (eq : PMF.pure u=PMF.pure v) : u=v := by
  have h : u∈(PMF.pure v).support := by rw [←eq];simp
  simpa using h
private theorem valDec (a : Wire input) (i : Arg) (x : input.D i) :
    (IDSlotDecode.decode Arg.r pr a).value i x=(if (IDRepeatedHost.readSlot (r:=i.r) (a.value i x)).isSome then a.value i x else []) := by
  have e := IDSlotDecode.execution Arg.r pr a i x
  rw [(IDSlotDecode.decode Arg.r pr a).run] at e
  exact pureInj e
theorem execution {h : ℕ} (i : Arg) (marked : Bool) (ch : Fin 4) (q : W) (b : Bool) (tag : W)
    (ss : Fin i.r → Slot h) (tagOk : ∃ j : Fin i.r, tag=unary j)
    (cap : (packet q b tag ss).length ≤ i.N) :
    ((route marked ch).gate i).M.run (packet q b tag ss)=PMF.pure (optionWord (target marked ch q b tag ss)) := by
  obtain ⟨j,rfl⟩ := tagOk
  have ex := (route marked ch).run i ⟨_,cap⟩
  apply ex.trans
  apply congrArg PMF.pure
  let w := packet q b (unary j) ss
  let x : input.D i := ⟨w,cap⟩
  have field (k : ℕ) : ((root input).atField k).value i x=nth k w := raw_value i w cap k
  change (route marked ch).value i x=_
  have mark := IDMarkedDispatch.marked j ((root input).atField 0) ((root input).atField 2) i x
    (by rw [field];simp [w,packet,nth_tuple,List.getD])
  rw [(IDMarkedDispatch.gate _ _).run] at mark
  have mk := pureInj mark
  have lk : (lookup Arg.r pr (((root input).atField 0).atField 0) ((root input).atField 3)).value i x=
      IDHostSelect.walk i.r (nth 0 q) (encodeTuple (List.ofFn fun a => slot (ss a))) := by
    change IDHostSelect.walk _ (nth 0 (nth 0 w)) (nth 3 w)=_
    simp [w,packet,nth_tuple,List.getD]
  simp only [field,w,packet,nth_tuple,List.getD_cons_zero,List.getD_cons_succ] at mk
  have selq : ((root input).atField 0).value i x=q := by rw [field];simp [w,packet,nth_tuple,List.getD]
  have phase : ((root input).atField 1).value i x=[b] := by rw [field];simp [w,packet,nth_tuple,List.getD]
  have decoded := valDec ((root input).atField 0) i x
  rw [selq] at decoded
  have lit (t : W) : (literal input t).value i x=t := rfl
  have send : (tupleW [(root input).atField 0]).value i x=encodeTuple [q] := by rw [tuple_value];simp [selq]
  have msg : (tupleW [((root input).atField 0).atField 1]).value i x=encodeTuple [nth 1 q] := by rw [tuple_value];simp only [List.map_cons,List.map_nil,value_at];change encodeTuple [nth 1 (nth 0 w)]=_;simp [w,packet,nth_tuple,List.getD]
  have cond (c : Prop) [Decidable c] (t f : Wire input) : (if c then t else f).value i x=if c then t.value i x else f.value i x := by split <;> rfl
  simp only [route,cond,sel,send,msg,phase,lit,decoded,lk,mk]
  by_cases c0 : ch=0
  · cases b <;> simp [target,c0,optionWord]
  by_cases c1 : ch=1
  · cases marked <;> simp [target,c0,c1,optionWord]
  simp only [if_neg c0,if_neg c1,target]
  cases b with
  | false => simp [optionWord]
  | true =>
    simp only [ite_true]
    cases read : IDRepeatedHost.readSlot (r:=i.r) q with
    | none => cases marked <;> by_cases c2 : ch=2 <;> simp [read,c2,optionWord]
    | some pair =>
      obtain ⟨k,m⟩ := pair
      have hit := point q ss k m read
      have qq := (IDMarkedDispatch.read_iff ..).mp read
      have out : nth 1 q=m := by rw [qq];simp [nth_tuple,List.getD]
      have ne : q≠[] := by rw [qq];simp [encodeTuple_cons,frame]
      have inj : unary j=unary k ↔ k=j := by
        constructor
        · intro eq;apply Fin.ext;symm;simpa [unary] using congrArg List.length eq
        · rintro rfl;rfl
      rw [hit]
      cases marked <;> by_cases c2 : ch=2 <;> cases st : ss k <;> by_cases same : k=j <;>
        simp [read,optionWord,c2,hit,st,slot,ne,out,inj,same,encodeTuple_cons,frame]
      all_goals subst k; simp [st]
theorem uniform : ∃ K d : ℕ,∀ (i : Arg) (m : Bool) (c : Fin 4),
    ((route m c).gate i).M.cost≤K*(size i+1)^d := by
  let g := fun (j : Bool × Fin 4) (i : Arg) => ((route j.1 j.2).gate i).bound
  have poly (s : Finset (Bool × Fin 4)) : Poly size (fun i => ∑ j ∈ s,g j i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=size) 0)
    | insert j s fresh ih => simpa only [Finset.sum_insert fresh] using ((route j.1 j.2).cost.add ih)
  obtain ⟨K,d,H⟩ := poly Finset.univ
  refine ⟨K,d,fun i m c => ((route m c).gate i).cost.trans ((?_ : g (m,c) i≤_).trans (H i))⟩
  exact Finset.single_le_sum (fun x _ => Nat.zero_le (g x i)) (Finset.mem_univ (m,c))
end Foundations.IDRequestRoute
