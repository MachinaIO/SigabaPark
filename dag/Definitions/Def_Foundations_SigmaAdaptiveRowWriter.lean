import Definitions.Def_Foundations_SigmaAdaptiveHandoff

namespace Foundations.SigmaAdaptiveRowWriter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib IDNamedFork SigmaAdaptiveStop
open SigmaAdaptiveQueue SigmaAdaptiveHandoff SigmaReplayTapeLayout
open ShamirRoot Yao.PrepWriter Cascade.PacketRoute
def form (N g n k ell : ℕ) (hit : Bool) : Writer :=
  let payload := tuple [slice 1 0 k,slice 2 0 ell,lit (List.replicate (g+n-(k+ell)) false)]
  tuple [if hit then slice 4 0 1 else lit [false],tuple [payload,field N 5]]
def search (N g n ell : ℕ) : List ℕ → Writer
  | [] => form N g n 0 0 false
  | k::ks => test 3 k (form N g n k ell true) (search N g n ell ks)
noncomputable def stage (N g n ell : ℕ) := route N [1,2,3,4,5] (search N g n ell (List.range (g+1)))
def marks {B h : ℕ} (A : Machine 1) (x b : List Bool) (v : Fin B → C h) (j : Fin B) :=
  List.ofFn fun k : Fin (b.length+1) => marked A x b v j k.val
theorem bit {B h : ℕ} (A : Machine 1) (x b : List Bool) (v : Fin B → C h) (j : Fin B) (k : ℕ) (hk : k≤b.length) :
    hd ((marks A x b v j).drop k)=marked A x b v j k := by
  change ((marks A x b v j).drop k).headD false=_
  rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_drop]
  simp only [marks,Nat.add_zero,List.getElem?_ofFn,dif_pos (by omega : k<b.length+1),Option.getD_some]
def pick (N g n ell : ℕ) (e : Env) (p : ℕ → Bool) (ks : List ℕ) :=
  match ks.find? p with
  | none => (form N g n 0 0 false).value e
  | some k => (form N g n k ell true).value e
theorem search_value (N g n ell : ℕ) (e : Env) (p : ℕ → Bool) (ks : List ℕ)
    (ok : ∀ k∈ks,hd ((e 3).drop k)=p k) : (search N g n ell ks).value e=pick N g n ell e p ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have atK := ok k (by simp)
    have tail := ih (fun z hz => ok z (by simp [hz]))
    cases h : p k <;> simp [search,test,atK,h,pick,List.find?_cons] at tail ⊢ <;> assumption
theorem run {h : ℕ} (i : Config) (N : ℕ) (A : Machine 1) (x coins : List Bool) (v : Fin i.B → C h) (j : Fin i.B)
    (flag : Bool) (r : List Bool) (cg : coins.length=i.g) (cw : i.B*h=i.n)
    (fit : (encodeTuple [coins,full v,marks A x coins v j,[flag],r]).length ≤ N) :
    let row := rowOf i A x coins v j flag r
    (stage N i.g i.n (j.val*h)).M.run (encodeTuple [coins,full v,marks A x coins v j,[flag],r])=
      PMF.pure (encodeTuple [[row.1],row.2]) := by
  intro row
  let ws := [coins,full v,marks A x coins v j,[flag],r]
  let e := env (GlueP.ld [1,2,3,4,5] ws)
  have rr := (field_len ws r (by simp [ws])).trans fit
  have ev : e 3=marks A x coins v j := by simp [e,ws,env,port,GlueP.ld,GlueP.updApp]
  have testBit (k : ℕ) (hk : k∈List.range (i.g+1)) : hd ((e 3).drop k)=marked A x coins v j k := by
    rw [ev];apply bit;rw [List.mem_range] at hk;omega
  rw [stage,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  apply congrArg PMF.pure
  change (search N i.g i.n (j.val*h) (List.range (i.g+1))).value e=_
  rw [search_value _ _ _ _ e (marked A x coins v j) _ testBit]
  have vn : (full v).length=i.n := (SigmaReplayTapeLayout.width v).trans cw
  have ell : j.val*h ≤ i.n := cw ▸ Nat.mul_le_mul_right _ j.isLt.le
  unfold pick
  rw [←cg]
  change (match stop A x coins v j with | none => _ | some k => _)=_
  cases st : stop A x coins v j with
  | none =>
    simp [row,rowOf,SigmaAdaptiveStop.row,st,form,value_tuple,slice,field,lit,e,ws,env,port,GlueP.ld,GlueP.updApp,
      SigmaAdaptiveSplice.job,List.take_of_length_le rr,cg,cw]
  | some k =>
    have klen := (SigmaAdaptiveStop.first A x coins v j k st).1
    simp [row,rowOf,SigmaAdaptiveStop.row,st,form,value_tuple,slice,field,lit,e,ws,env,port,GlueP.ld,GlueP.updApp,prior,
      SigmaAdaptiveSplice.job,List.take_of_length_le rr,cg,cw,vn,Nat.min_eq_left ell,Nat.min_eq_left klen,Nat.min_eq_left (cg ▸ klen : k ≤ i.g)]
end Foundations.SigmaAdaptiveRowWriter
