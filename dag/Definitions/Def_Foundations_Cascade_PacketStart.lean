import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_Cascade_ReachablePacket

/-! # Initializing the cascade packet

Two capped level samplers prepend unary indices to the packet. The formatter
uses their values on the first query and restores the existing context on
subsequent queries. Both draws can be discarded without changing the law.
-/
namespace Foundations.Cascade.PacketStart
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP GGMHM Yao.PrepWriter ShamirRoot PacketRoute PrivateState ForwardPacket

def pushP : Prog 42 := .prim (.copy 41 0) ⨾ .prim (.cons 41 false)

noncomputable def push (N : ℕ) : Stage :=
  ⟨pM pushP N,KM*(N+2+1)^2,cost_pM_le _ (show pushP.LoopFree from ⟨trivial,trivial⟩) _⟩

noncomputable def sample (N cap t : ℕ) : Stage :=
  seq (push N) (first (N+1) ⟨LevelSample.machine cap t,_,LevelSample.cost_machine cap t⟩)

theorem sample_run (N cap t : ℕ) (x : Word) (hx : x.length≤N) :
    (sample N cap t).M.run x =
      ((LevelSample.machine cap t).run []).map (fun w => MultiTapeTM.frame w ++ x) := by
  have hp : (push N).M.run x = PMF.pure (MultiTapeTM.frame [] ++ x) := by
    rw [push,run_pM_law _ (show pushP.LoopFree from ⟨trivial,trivial⟩) _ _ hx,
      law_eq_run_of_coinFree _ (show pushP.CoinFree from rfl),PMF.pure_map]
    simp [pushP,run_seq,run_prim,Prim.apply,inputStore]
  rw [sample,followed _ _ _ _ hp,first,Carry.run_onFirst _ _ _ _ (by simp;omega)]

theorem unary_sample (cap t : ℕ) (w : Word) (h : w∈((LevelSample.machine cap t).run []).support) :
    unary w.length=w := by
  rw [LevelSample.run_machine] at h
  obtain ⟨j,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  simp [unary]

def formatter (N T : ℕ) : Writer :=
  tuple [field N 3, blank 4
    (tuple [field N 2,field N 1,lit (NMAC.FreshTable.enc T []),lit []]) (field N 4)]

noncomputable def pack (N T : ℕ) := route N [1,2,3,4] (formatter N T)

theorem pack_run (N T : ℕ) (i w q saved : Word)
    (hi : (encodeTuple [i,w,q,saved]).length≤N) :
    (pack N T).M.run (encodeTuple [i,w,q,saved]) = PMF.pure (encodeTuple [q,
      if saved=[] then encodeTuple [w,i,NMAC.FreshTable.enc T [],[]] else saved]) := by
  rw [pack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hi]
  have hl (v : Word) (h : v∈[i,w,q,saved]) : v.length≤N := (field_len _ _ h).trans hi
  have hi' := hl i (by simp)
  have hw := hl w (by simp)
  have hq := hl q (by simp)
  have hs := hl saved (by simp)
  by_cases h : saved=[] <;>
    simp (config:={decide:=true}) [formatter,value_tuple,blank,field,slice,env,port,ld,updApp,
      Function.update_apply,h,List.take_of_length_le,hi',hw,hq,hs,lit]

noncomputable def stage (N T ell t1 t2 : ℕ) : Stage :=
  seq (sample N ell t1) (seq (sample (N+2*ell+1) (2^t2) t2)
    (pack (N+2*ell+2*(2^t2)+2) T))

theorem stage_run (N T ell t1 t2 : ℕ) (q : Word) (st : Private)
    (hx : (encodeTuple [q,ContextTape.persistent T st]).length≤N) :
    (stage N T ell t1 t2).M.run (encodeTuple [q,ContextTape.persistent T st]) =
      (start (indices ell t1 t2) ([],[]) st).map (fun ctx => encodeTuple [q,ContextTape.code T ctx]) := by
  let x := encodeTuple [q,ContextTape.persistent T st]
  let dw := (LevelSample.machine ell t1).run []
  let di := (LevelSample.machine (2^t2) t2).run []
  let finish := fun w i : Word => encodeTuple [q,if ContextTape.persistent T st=[] then
    encodeTuple [w,i,NMAC.FreshTable.enc T [],[]] else ContextTape.persistent T st]
  trans dw.bind fun w => di.map (finish w)
  · rw [stage,ShamirRoot.seq,Machine.run_andThenLin,sample_run _ _ _ _ hx,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    have hl := ReachablePacket.sample_bound _ _ w hw
    change (ShamirRoot.seq _ _).M.run (MultiTapeTM.frame w ++ x)=_
    rw [ShamirRoot.seq,Machine.run_andThenLin,sample_run _ _ _ _ (by simp [Prog.length_frame,x] at *;omega),PMF.bind_map,
      ← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro i hi
    have hi' := ReachablePacket.sample_bound _ _ i hi
    apply pack_run
    simp only [encodeTuple_cons,List.length_append,Prog.length_frame,encodeTuple_nil,List.length_nil] at hx ⊢
    omega
  · cases st with
    | none =>
      simp only [indices,start,PMF.map_bind,PMF.map_comp]
      apply Probability.PMF.bind_congr_on_support
      intro w hw
      apply Probability.PMF.map_congr_on_support
      intro i hi
      simp [finish,ContextTape.persistent,ContextTape.code,Function.comp_def,
        unary_sample _ _ w hw,unary_sample _ _ i hi,RedLookup.tableWord,NodeDispatch.encoded,
        RedLookup.tagged,CacheLookup.nodes,encodeTuple_nil]
    | some ctx =>
      have hn : ContextTape.code T ctx ≠ [] := by simp [ContextTape.code,encodeTuple_cons,MultiTapeTM.frame]
      simp only [finish,ContextTape.persistent,hn,ite_false,start,PMF.pure_map]
      have hmap (w : Word) : di.map (fun _ : Word => encodeTuple [q,ContextTape.code T ctx]) =
          PMF.pure (encodeTuple [q,ContextTape.code T ctx]) := PMF.map_const .. 
      simp [hmap];exact PMF.map_const ..

end Foundations.Cascade.PacketStart
