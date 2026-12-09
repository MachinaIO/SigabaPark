import Definitions.Def_Foundations_Cascade_CellExecution

/-! # Resumption of short and long cascade queries

The long path reuses a node's insertion position. The serialized update
replaces its record or appends a fresh one. Short queries draw an independent
answer and carry the node table unchanged.
-/
namespace Foundations.Cascade.NodeExecution
open SigabaNeo SigabaNeo.Tape.Prog Cslib NMAC ShamirRoot PacketChain PacketRoute ResumeRoutes ResumeMachine
open GGM GGMHM CacheLookup RedLookup NodeDispatch LazyChildren LazySim BoundedDispatch CellExecution
abbrev Word := List Bool
def nsWord (ts : Nodes) := tableWord (encoded ts)
def out (z : Word × Nodes) := encodeTuple [z.1,nsWord z.2]

theorem count_nodes (ts : Nodes) : (encoded ts).length=ts.length := by simp [encoded,tagged,nodes]

theorem selected (p : PRF.Params) (T N i : ℕ) (u : List Word) (ts : Nodes) (ht : ts.length≤T)
    (hi : (encodeTuple [encodeTuple u,nsWord ts,unary i]).length≤N) :
    (select p.keyLen T N).M.run (encodeTuple [encodeTuple u,nsWord ts,unary i])=
      (chooseCell (fresh p i) u 0 ts).map SelectCell.bytes := by
  have hlen : (nsWord ts).length≤N := (field_len _ _ (by simp : nsWord ts∈[encodeTuple u,nsWord ts,unary i])).trans hi
  apply SelectCell.run_machine p _ _ _ _ i ts u ht (entry_ok N _ hlen) _ (by omega) hi
  intro c hc
  have hl : lookV (encoded ts) (encodeTuple u)=some (payload c) := by
    rw [encoded,look_tagged,nodes,lookN_map,hc];rfl
  have hh := lookV_len (N+1) (encoded ts) (encodeTuple u) (entry_ok N _ hlen)
  rw [hl] at hh
  change (payload c).2.length < N+1+1 at hh
  omega

theorem selected_ok (p : PRF.Params) (T ell i : ℕ) (u : List Word) (ts : Nodes)
    (h : NodesOK ell p.inLen p.keyLen T ts) (c : Cell) (hc : c∈(chooseCell (fresh p i) u 0 ts).support) :
    CellsOK p.inLen p.keyLen T c := by
  unfold chooseCell at hc
  split at hc
  · rename_i v hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hc
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact (h.2 _ (List.mem_of_find?_eq_some he)).2
  · exact CacheGrowth.fresh_ok _ _ _ _ _ hc

theorem write (T N : ℕ) (u : List Word) (r : Word × Cell) (ts : Nodes)
    (ht : ts.length≤T) (hi : (encodeTuple [CellExecution.answer r,encodeTuple u,nsWord ts]).length≤N) :
    (updateNode T N).M.run (encodeTuple [CellExecution.answer r,encodeTuple u,nsWord ts])=
      PMF.pure (out (r.1,update u r.2 ts)) := by
  apply pure_chain _ _ _ _ (longWrite_run _ _ _ _ hi)
  intro h
  let a := r.1
  let c := r.2
  let tag := [(payload c).1]
  let data := (payload c).2
  have eq1 : CellExecution.answer r ++ encodeTuple [encodeTuple u,nsWord ts] =
      encodeTuple [a,SelectCell.bytes c,encodeTuple u,nsWord ts] := by
    simp [CellExecution.answer,a,c,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq1] at h ⊢
  apply pure_chain _ _ _ _ (nodeParts_run _ _ _ _ _ h)
  intro hh
  have eq2 : SelectCell.bytes c ++ encodeTuple [a,encodeTuple u,nsWord ts] =
      encodeTuple [tag,data,a,encodeTuple u,nsWord ts] := by
    simp [SelectCell.bytes,tag,data,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq2] at hh ⊢
  apply pure_carry _ _ _ _ _ (nsWord (update u c ts)) _ (nodePut_run _ _ _ _ _ _ hh)
  · intro hb
    let arg := encodeTuple [encodeTuple u,encE (record u c),nsWord ts]
    have harg := (field_len (arg::[a]) arg (List.mem_cons_self ..)).trans hb
    have hent := (field_len _ (encE (record u c)) (by simp : encE (record u c)∈[encodeTuple u,encE (record u c),nsWord ts])).trans harg
    have hns := (field_len _ (nsWord ts) (by simp : nsWord ts∈[encodeTuple u,encE (record u c),nsWord ts])).trans harg
    exact run_write_node _ _ _ _ u c ts ht hns (Nat.lt_succ_of_le hent) (entry_ok _ _ hns) harg
  · intro hpost;exact nodeOut_run _ _ _ hpost

theorem long_run (s k n ell T N i : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (x a : Word) (u xs : List Word) (ts : Nodes) (hn : NodesOK ell n k T ts) (hk : validKeys k ts)
    (ha : a.length=k) (hx : x.length=n) (hl : xs.length+1≤ell) (hs : ∀ b∈xs,b.length=n)
    (hi : (encodeTuple [encodeTuple u,x,encodeTuple xs,a,nsWord ts,unary i]).length≤N) :
    (long s k n ell T f N).M.run (encodeTuple [encodeTuple u,x,encodeTuple xs,a,nsWord ts,unary i])=
      (chooseCell (fresh (prfP s k n) i) u 0 ts).bind fun c =>
        (runCell s k n ell f (fun _ => a) x xs c).map (fun z => out (z.1,update u z.2 ts)) := by
  apply carry_run _ _ _ _ _ _ (longPrep_run _ _ _ _ _ _ _ hi) _ SelectCell.bytes (by
    intro h
    apply selected (prfP s k n) T _ i u ts hn.1
    exact (field_len _ _ (List.mem_cons_self ..)).trans h)
  intro c hsel hb
  rw [← PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (longEval_run _ _ _ _ _ _ _ hb) _ CellExecution.answer (by
    intro hh
    exact eval_run s k n ell T _ f F hc hw x a xs c ha hx hl hs
      (choose_ok _ _ _ _ _ _ _ hk _ hsel) (selected_ok (prfP s k n) T ell i u ts hn c hsel)
      ((field_len _ _ (List.mem_cons_self ..)).trans hh))
  intro r _ hh
  exact write T _ u r ts hn.1 hh

theorem run (s k n ell T N w i : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (xs : List Word) (a : Word) (ts : Nodes) (hn : NodesOK ell n k T ts) (hk : validKeys k ts)
    (ha : a.length=k) (hl : xs.length≤ell) (hs : ∀ x∈xs,x.length=n)
    (hi : (encodeTuple [SplitQuery.out w xs,a,nsWord ts,unary i]).length≤N) :
    (ResumeMachine.dispatch s k n ell T f N).M.run (encodeTuple [SplitQuery.out w xs,a,nsWord ts,unary i]) =
      (NodeDispatch.dispatch s k n ell w i f (fun _ => a) xs ts).map out := by
  apply pure_chain _ _ _ _ (expandSplit_run _ _ _ _ _ hi)
  intro h
  by_cases shortQ : xs.length≤w
  · have eq : SplitQuery.out w xs ++ encodeTuple [a,nsWord ts,unary i]=
        encodeTuple [[],encodeTuple (xs.take w),[],[],a,nsWord ts,unary i] := by
      simp [SplitQuery.out,shortQ,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    rw [eq] at h ⊢
    apply pure_chain _ _ _ _ (depthArgs_run _ _ _ _ _ _ _ _ h)
    intro hh
    rw [PacketBranch.run_stage _ _ _ _ _ _ hh,if_pos rfl,NodeDispatch.dispatch,if_pos (by omega),
      PMF.map_comp,short_run _ _ _ ((field_len _ _ (List.mem_cons_self ..)).trans hh)]
    rfl
  · let x := xs.getD w []
    let tail := xs.drop (w+1)
    have eq : SplitQuery.out w xs ++ encodeTuple [a,nsWord ts,unary i]=
        encodeTuple [[true],encodeTuple (xs.take w),x,encodeTuple tail,a,nsWord ts,unary i] := by
      simp [SplitQuery.out,shortQ,encodeTuple_cons,encodeTuple_nil,List.append_assoc,x,tail]
    rw [eq] at h ⊢
    apply pure_chain _ _ _ _ (depthArgs_run _ _ _ _ _ _ _ _ h)
    intro hh
    rw [PacketBranch.run_stage _ _ _ _ _ _ hh,if_neg (by decide),NodeDispatch.dispatch,if_neg (by omega),PMF.map_bind]
    have hix : w<xs.length := by omega
    have hx : x.length=n := by unfold x;rw [List.getD_eq_getElem _ _ hix];exact hs _ (List.getElem_mem hix)
    simp only [PMF.map_comp,Function.comp_def]
    exact long_run s k n ell T _ i f F hc hw x a _ tail ts hn hk ha hx
      (by unfold tail;rw [List.length_drop];omega) (fun b h => hs b (List.mem_of_mem_drop h))
      ((field_len _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hh)

end Foundations.Cascade.NodeExecution
