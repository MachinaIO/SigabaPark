import Definitions.Def_Foundations_IDPrivatePort
/-! # Distribution of the four-channel continuation on arbitrary requests
Each forwarded answer resumes the original caller. A canonical unmarked slot
runs its own verifier transition; invalid requests preserve the entire bank. -/
namespace Foundations.IDPrivatePortLaw
open SigabaNeo Cslib IDHostCircuit ShamirRoot IDPrivateRouter IDPrivatePort
noncomputable def resume {r : ℕ} (mark : Fin r) (ch : Fin 4) (vk q w : W) (phase : Bool) (l : List W) (v : W) :=
  let s := state vk phase l
  let idle := encodeTuple [[],s]
  if ch=0 then if phase then idle else encodeTuple [w,s]
  else if ch=1 then encodeTuple [w,state vk true l]
  else if phase then
    if q=encodeTuple [unary mark,nth 1 q] then encodeTuple [w,s]
    else if (if (IDRepeatedHost.readSlot (r:=r) q).isSome then q else [])=[] then idle
    else encodeTuple [nth 0 v,encodeTuple [vk,[true],nth 1 v]]
  else idle
attribute [local irreducible] IDPrivatePort.packet IDPrivatePort.invoke IDPrivatePort.capture IDPrivatePort.post IDPrivatePort.choose IDSlotDecode.decode
theorem selected (i : Job) (ch : Fin 4) (vk q w : W) (phase : Bool) (l : List W) (v : W)
    (fit : (encodeTuple [packed vk q w phase l,v]).length ≤ i.N) :
    ((IDPrivatePort.choose ch).gate i).M.run (encodeTuple [packed vk q w phase l,v]) =
      PMF.pure (resume i.mark ch vk q w phase l v) := by
  let d : input.D i := ⟨_,fit⟩
  apply ((IDPrivatePort.choose ch).run i d).trans
  apply congrArg PMF.pure
  have eq (a b t f : B) : (IDMarkedDispatch.choose a b t f).value i d =
    (if a.value i d=b.value i d then t.value i d else f.value i d) := rfl
  have lit (w : W) : (literal input w).value i d=w := rfl
  have label : tag.value i d=unary i.mark := rfl
  have base : (root input).value i d=encodeTuple [packed vk q w phase l,v] := rfl
  have decoded (x : B) : (IDSlotDecode.decode Job.r rprice x).value i d =
      (if (IDRepeatedHost.readSlot (r:=i.r) (x.value i d)).isSome then x.value i d else []) := by
    have h := IDSlotDecode.execution Job.r rprice x i d
    rw [(IDSlotDecode.decode Job.r rprice x).run] at h
    have m := congrArg PMF.support h
    simpa using m
  fin_cases ch <;> cases phase <;> simp (config:={decide:=true}) only [IDPrivatePort.choose,resume,eq,lit,
    label,decoded,tuple_value,List.map_cons,List.map_nil,value_at,base,packed,state,nth_tuple,
    List.getD_cons_zero,List.getD_cons_succ,ite_true,ite_false,Bool.false_eq_true,reduceCtorEq] <;> rfl
private theorem pairThen (n : ℕ) (u v : Stage) (tail : ℕ → Stage) (x : W) (fit : x.length≤n)
    (first : u.M.run x=PMF.pure x) (f : W → W)
    (last : ∀ N b,(encodeTuple [x,b]).length≤N → (tail N).M.run (encodeTuple [x,b])=PMF.pure (f b)) :
    (seq (IDHostPacket.pair n u v) (tail (IDHostPacket.pair n u v).bound)).M.run x=(v.M.run x).map f := by
  let s := IDHostPacket.pair n u v
  have cap : s.M.run x=(v.M.run x).map (fun b => encodeTuple [x,b]) := by
    dsimp only [s]
    rw [IDHostPacket.pair_run _ _ _ _ fit,first,PMF.pure_bind]
  change (s.M.andThenLin _).run x=_
  rw [Machine.run_andThenLin,cap,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro b hb
  exact last s.bound b (IDHostPacket.size_of_support s x _ (by
    rw [cap];exact (PMF.mem_support_map_iff ..).mpr ⟨b,hb,rfl⟩))
theorem run (i : Job) (ch : Fin 4) (M : Machine) (vk q w : W) (phase : Bool) (l : List W)
    (fit : (packed vk q w phase l).length ≤ i.N) :
    (post ch i M).M.run (packed vk q w phase l) =
      ((invoke (decide (ch=2)) i M).M.run (packed vk q w phase l)).map (resume i.mark ch vk q w phase l) := by
  let d : input.D i := ⟨_,fit⟩
  rw [post,capture]
  apply pairThen i.N ((root input).gate i) _ (fun N => (IDPrivatePort.choose ch).gate (rebudget i N))
    _ fit ((root input).run i d)
  intro N b hb
  exact selected (rebudget i N) ch vk q w phase l b hb
end Foundations.IDPrivatePortLaw
