import Definitions.Def_Foundations_IDPrivateCall
import Definitions.Def_Foundations_IDCheckedRegisters
/-! # Four-channel forwarding decisions with private verifier registers
The router reads only the phase and the selected public label. Its forwarding
decision is independent of every saved local verifier register. -/
namespace Foundations.IDPrivateRouter
open SigabaNeo Cslib IDHostCircuit MerkleBounds
structure Job where
  N : ℕ
  r : ℕ
  mark : Fin r
  pw : W
def size (i : Job) := i.N+i.r+i.pw.length
abbrev input : Input Job size where
  D := fun i => {w : W // w.length ≤ i.N}
  word := fun _ d => d.val
  cap := Job.N
  fits := fun _ d => d.property
  poly := linear (by intro i;unfold size;omega)
abbrev B := Wire input
def state (vk : W) (phase : Bool) (l : List W) := encodeTuple [vk,[phase],encodeTuple l]
def request (i : Job) (ch : Fin 4) (phase : Bool) (q : W) : Option W :=
  if ch=0 then if phase then none else some q
  else if ch=1 then some q
  else if phase && decide (q=encodeTuple [unary i.mark,nth 1 q]) then some (nth 1 q) else none
theorem rprice : Poly size Job.r := linear (by intro i;unfold size;omega)
noncomputable def tag : B := IDCheckedRegisters.param input (fun i => unary i.mark) (by
  apply linear;intro i;simp [unary,size];omega)
noncomputable def decision (ch : Fin 4) : B :=
  let x := root input
  let q := x.atField 0
  let phase := (x.atField 1).atField 1
  let yes := literal input [true]
  let no := literal input []
  let send := tupleW [q]
  if ch=0 then IDMarkedDispatch.choose phase yes no send
  else if ch=1 then send
  else IDMarkedDispatch.choose phase yes (IDMarkedDispatch.gate q tag) no
theorem run (i : Job) (ch : Fin 4) (vk q : W) (phase : Bool) (l : List W)
    (fit : (encodeTuple [q,state vk phase l]).length ≤ i.N) :
    ((decision ch).gate i).M.run (encodeTuple [q,state vk phase l]) =
      PMF.pure (IDRequestRoute.optionWord (request i ch phase q)) := by
  let d : input.D i := ⟨_,fit⟩
  apply ((decision ch).run i d).trans
  apply congrArg PMF.pure
  have eq (a b t f : B) : (IDMarkedDispatch.choose a b t f).value i d =
    (if a.value i d=b.value i d then t.value i d else f.value i d) := rfl
  have lit (w : W) : (literal input w).value i d=w := rfl
  have label : tag.value i d=unary i.mark := rfl
  have base : (root input).value i d=encodeTuple [q,state vk phase l] := rfl
  fin_cases ch <;> cases phase <;>
    simp (config:={decide:=true}) only [decision,request,eq,lit,IDMarkedDispatch.gate,label,tuple_value,List.map_cons,List.map_nil,value_at,
      base,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,state,ite_true,ite_false,IDRequestRoute.optionWord,
      Bool.false_and,Bool.true_and,decide_eq_true_eq,reduceCtorEq,Bool.false_eq_true] <;> try rfl
  all_goals split <;> rename_i h <;> first | rw [if_pos h] | rw [if_neg h] | skip <;> rfl
end Foundations.IDPrivateRouter
