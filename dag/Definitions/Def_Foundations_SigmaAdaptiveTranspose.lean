import Definitions.Def_Foundations_SigmaAdaptiveSchedule

namespace Foundations.SigmaAdaptiveTranspose
open SigabaNeo SigabaNeo.Tape Cslib IDNamedFork RSAHashStages RSAHashWires SigmaReplayTapeLayout
open SigmaAdaptiveSchedule (Config saved sizes)
def catAll : List Expr → Expr
  | [] => .literal []
  | a::l => .cat a (catAll l)
theorem catEval (xs : List Expr) (w : List Bool) (ws : List (List Bool)) :
    eval id w ws (catAll xs)=xs.flatMap (eval id w ws) := by induction xs <;> simp [catAll,eval, *]
def bit (j k : ℕ) : Expr := .take 1 (.drop j (.reg (4+k)))
def line (c : Config) (j : ℕ) := catAll (List.ofFn fun k : Fin (c.i.g+1) => bit j k.val)
def grid (c : Config) := catAll (List.ofFn fun j : Fin c.i.B => line c j.val)
def wire (c : Config) := tuple [.reg 0,.reg 1,grid c,.reg 2,.reg 3]
def widths (c : Config) := sizes c++List.replicate (c.i.g+1) c.i.B
noncomputable def stage (c : Config) := route (widths c) (wire c)
def columns (c : Config) (p : Fin c.i.B → Fin (c.i.g+1) → Bool) :=
  List.ofFn fun k => List.ofFn fun j => p j k
theorem value (c : Config) (b v flags recs : List Bool) (p : Fin c.i.B → Fin (c.i.g+1) → Bool) :
    let ws := saved b v flags recs++columns c p
    eval id (encodeTuple ws) ws (wire c)=encodeTuple [b,v,full p,flags,recs] := by
  intro ws
  let E := eval id (encodeTuple ws) ws
  have cell (j : Fin c.i.B) (k : Fin (c.i.g+1)) : E (bit j.val k.val)=[p j k] := by
    change (((ws[4+k.val]?).getD []).drop j.val).take 1=_
    have read : ws[4+k.val]?=some (List.ofFn fun t => p t k) := by
      simp only [ws,saved,List.cons_append,List.nil_append]
      rw [show 4+k.val=k.val+1+1+1+1 by omega]
      simp only [List.getElem?_cons_succ,columns,List.getElem?_ofFn,dif_pos k.isLt]
    rw [read,Option.getD_some]
    apply List.ext_getElem
    · simp;omega
    · intro z hl hr
      have zz : z=0 := by simpa using hr
      subst z
      simp [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
  have singles (u : List Bool) : (u.map (fun z => [z])).flatten=u := by induction u <;> simp [*]
  have row (j : Fin c.i.B) : E (line c j.val)=List.ofFn (p j) := by
    rw [show E (line c j.val)=(List.ofFn fun k : Fin (c.i.g+1) => bit j.val k.val).flatMap E by apply catEval]
    rw [List.flatMap_def,List.map_ofFn]
    change (List.ofFn fun k : Fin (c.i.g+1) => E (bit j.val k.val)).flatten=_
    simp only [cell]
    exact (congrArg List.flatten (List.map_ofFn (f:=p j) (g:=fun z => [z])).symm).trans (singles _)
  have matrix : E (grid c)=full p := by
    rw [show E (grid c)=(List.ofFn fun j : Fin c.i.B => line c j.val).flatMap E by apply catEval]
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,row,full,blocks]
  simp only [wire,eval_tuple,List.map_cons,List.map_nil]
  change encodeTuple [E (.reg 0),E (.reg 1),E (grid c),E (.reg 2),E (.reg 3)]=_
  rw [matrix];rfl
theorem run (c : Config) (b v flags recs : List Bool) (p : Fin c.i.B → Fin (c.i.g+1) → Bool)
    (sz : (saved b v flags recs).map List.length=sizes c) :
    (stage c).M.run (encodeTuple (saved b v flags recs++columns c p))=PMF.pure (encodeTuple [b,v,full p,flags,recs]) := by
  have lens : (columns c p).map List.length=List.replicate (c.i.g+1) c.i.B := by simp [columns,List.map_ofFn,Function.comp_def,List.replicate_succ]
  exact (route_run _ _ _ (by simpa [widths,List.map_append,sz,lens])).trans (congrArg PMF.pure (value ..))
end Foundations.SigmaAdaptiveTranspose
