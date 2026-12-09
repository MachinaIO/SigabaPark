import Definitions.Def_Foundations_MerkleVisitLoop
/-! # Register invariant of the Merkle visit loop -/
namespace Foundations.MerkleVisitLoopStep
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange MerkleVisitLoop
theorem start (B g : ℕ) (s : State) (guess : g≤B) (fit : Fits B s) :
    (init B g).ready (inputStore 0 (encodeTuple (fields s))) ∧
    (init B g).act (inputStore 0 (encodeTuple (fields s)))=view g s := by
  have hi:=fit (unary s.i) (by simp [fields]);have hp:=fit (encodeTuple s.path) (by simp [fields])
  have hk:=fit (encodeTuple s.pool) (by simp [fields]);have hc:=fit s.pk (by simp [fields])
  have ht:=fit s.tab (by simp [fields]);have hv:=fit s.prefixWord (by simp [fields])
  constructor
  · simp [init,Move.seq,Move.read,Move.literal,inputStore,fields,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,cap,unary] at * <;> omega
  · simp only [init,Move.seq,Move.read,Move.literal,fields,encodeTuple_cons,encodeTuple_nil,List.append_nil,
      Function.update_self,Function.update_of_ne,peel_frame,peel_single]
    funext j;fin_cases j <;> simp [inputStore,view,peel_frame,peel_single,List.append_assoc]
theorem advance (B g : ℕ) (s : State) (v k : W) (p ks : List W) (ps : s.path=v::p) (ks' : s.pool=k::ks)
    (fit : Fits B s) :
    (one B).ready (view g s) ∧ (one B).act (view g s)=view g (next g s v k p ks) := by
  have hc:=fit s.pk (by simp [fields]);have hv:=fit s.prefixWord (by simp [fields])
  have hp:=fit (encodeTuple s.path) (by simp [fields]);have hk:=fit (encodeTuple s.pool) (by simp [fields])
  rw [ps,encodeTuple_cons,List.length_append,MultiTapeTM.length_frame] at hp
  rw [ks',encodeTuple_cons,List.length_append,MultiTapeTM.length_frame] at hk
  constructor
  · by_cases h : s.i=g <;> simp [one,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Move.equal,Move.choose,Move.clear,
      tick,view,ps,ks',encodeTuple_cons,encodeTuple_nil,peel_frame,MultiTapeTM.length_frame,List.append_assoc,cap,unaryEq,h,hd] <;> omega
  · by_cases h : s.i=g <;>
      simp [one,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Move.equal,Move.choose,Move.clear,tick,ps,ks',
        encodeTuple_cons,encodeTuple_nil,peel_frame,unaryEq,h,hd,view,List.append_assoc]
      <;> funext j <;> fin_cases j <;>
      simp [view,next,GGM.encE,ps,ks',h,hd,unaryEq,unaryNext,encodeTuple_cons,encodeTuple_nil,peel_frame,List.append_assoc]
end Foundations.MerkleVisitLoopStep
