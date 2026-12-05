import Definitions.Def_Foundations_Cascade_NodeExecution

/-! # History lookup, early exits and resumption of a fresh packet

The exhausted-clock and rejected-query paths return an empty answer. A hit
returns its cached answer. A fresh accepted query executes the node dispatch
and writes the response into both history representations.
-/
namespace Foundations.Cascade.HistoryExecution
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing NMAC PacketChain PacketRoute ShamirRoot
open ResumeMachine ResumeRoutes LazyChildren LazySim ForwardPacket NodeExecution ReachablePacket
abbrev Word := List Bool
def ws (T : ℕ) (q a : Word) (c : Context) :=
  [q,a,unary c.1.1,unary c.1.2,nsWord c.2.2,FreshTable.cache c.2.1,PairMachine.table c.2.1,unary (T-c.2.1.length)]
def packet (T : ℕ) (a : Word) (c : Context) := encodeTuple [a,ContextTape.code T c]

theorem fresh_run (s k n ell s' T I N : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (xs : List Word) (a : Word) (c : Context) (hg : Good (cp (prfP s k n) ell s') T I c)
    (ha : a.length=k) (hl : xs.length≤ell) (hs : ∀ x∈xs,x.length=n)
    (hi : (encodeTuple (ws T (encodeTuple xs) a c)).length≤N) :
    (ResumeMachine.fresh s k n ell T f N).M.run (encodeTuple (ws T (encodeTuple xs) a c)) =
      (NodeDispatch.dispatch s k n ell c.1.1 c.1.2 f (fun _ => a) xs c.2.2).map fun z =>
        packet T z.1 (c.1,c.2.1++[(xs,z.1)],z.2) := by
  apply pure_carry _ _ _ _ _ (SplitQuery.out c.1.1 xs) _ (splitArgs_run _ _ _ _ _ _ _ _ _ hi)
  · intro _;exact SplitQuery.run_machine n ell _ xs hg.1 hl hs
  · intro hb
    rw [← PMF.bind_pure_comp]
    apply carry_run _ _ _ _ _ _ (dispatchArgs_run _ _ _ _ _ _ _ _ _ _ hb) _ out (by
      intro hh
      exact NodeExecution.run s k n ell T _ _ _ f F hc hw xs a _ (nodes_mono hg.2.2.1.1 hg.2.2.2.1)
        hg.2.2.2.2 ha hl hs ((field_len _ _ (List.mem_cons_self ..)).trans hh))
    intro z _ hh
    apply pure_chain _ _ _ _ (writeHistory_run _ _ _ _ _ _ _ _ hh)
    intro h
    have he : out z ++ encodeTuple [encodeTuple xs,unary c.1.1,unary c.1.2,FreshTable.cache c.2.1,
      PairMachine.table c.2.1,unary (T-c.2.1.length)] = encodeTuple [z.1,nsWord z.2,encodeTuple xs,unary c.1.1,
      unary c.1.2,FreshTable.cache c.2.1,PairMachine.table c.2.1,unary (T-c.2.1.length)] := by
      simp [out,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    rw [he] at h ⊢
    rw [save_run _ _ _ _ _ _ _ _ _ h]
    simp only [packet,ContextTape.code,FreshTable.enc,FreshTable.cache_snoc,FreshTable.table_snoc,GGM.encE,
      List.length_append,List.length_singleton,Nat.sub_add_eq,unary,List.tail_replicate,Function.comp_apply]
    rfl

def fields : Option (Bool × Word) → List Word
  | none => [[],[],[]]
  | some (t,v) => [[true],[t],v]

theorem fields_eq (r : Option (Bool × Word)) : RedLookup.resultWord r=encodeTuple (fields r) := by
  cases r with
  | none => rfl
  | some z => cases z;rfl

def seen (r : Option (Bool × Word)) := if r.isSome then [true] else []
def tag (r : Option (Bool × Word)) := match r with | none => [] | some (b,_) => [b]
def value (r : Option (Bool × Word)) := match r with | none => [] | some (_,a) => a

theorem fields_spec (r : Option (Bool × Word)) : fields r=[seen r,tag r,value r] := by
  cases r with
  | none => rfl
  | some z => cases z;rfl

theorem lookup_run (s k n ell T N : ℕ) (f : Impl PRF.sig) (q a bad : Word) (c : Context)
    (D : PMF Word) (ht : c.2.1.length≤T) (r : Option (Bool × Word))
    (hr : GGM.lookV (FreshTable.tags c.2.1) q=r)
    (hi : (encodeTuple (bad::ws T q a c)).length≤N)
    (reject : bad≠[] ∨ T≤c.2.1.length → PMF.pure (packet T [] c)=D)
    (hit : ∀ t v,r=some (t,v) → bad=[] → c.2.1.length<T → PMF.pure (packet T v c)=D)
    (freshCase : r=none → bad=[] → c.2.1.length<T → ∀ B,(encodeTuple (ws T q a c)).length≤B →
      (ResumeMachine.fresh s k n ell T f B).M.run (encodeTuple (ws T q a c))=D) :
    (lookupAndRun s k n ell T f N).M.run (encodeTuple (bad::ws T q a c))=D := by
  apply pure_carry _ _ _ _ _ (RedLookup.resultWord r) _ (lookupArgs_run _ _ _ _ _ _ _ _ _ _ hi)
  · intro hb
    let arg := encodeTuple [q,FreshTable.cache c.2.1]
    have ha : arg.length≤_ := (field_len _ arg (List.mem_cons_self ..)).trans hb
    rw [← hr]
    exact RedLookup.run_lookupM _ _ _ (FreshTable.tags c.2.1) q (by simpa [FreshTable.tags] using ht)
      (CellExecution.entry_ok _ _ ((field_len _ _ (List.mem_cons_of_mem q (List.mem_cons_self ..))).trans ha)) ha
  · intro hb
    apply pure_chain _ _ _ _ (expandLookup_run _ _ _ _ _ _ _ _ _ _ _ hb)
    intro hh
    have he : RedLookup.resultWord r ++ encodeTuple (bad::ws T q a c) =
        encodeTuple (seen r::tag r::value r::bad::ws T q a c) := by
      rw [fields_eq,fields_spec];simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    unfold ws at he
    rw [he] at hh ⊢
    apply pure_chain _ _ _ _ (guard_run _ _ _ _ _ _ _ _ _ _ _ _ _ hh)
    intro hb'
    rw [PacketBranch.run_stage _ _ _ _ _ _ hb']
    have hleft := (field_len _ _ (List.mem_cons_self ..)).trans hb'
    have hright := (field_len _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hb'
    by_cases hbad : bad=[]
    · by_cases room : c.2.1.length<T
      · have hrm : unary (T-c.2.1.length)≠[] := by
          intro h;have := congrArg List.length h;simp [unary] at this;omega
        cases h : r with
        | none =>
          simp only [hbad,ite_true,hrm,ite_false,h,seen,Option.isSome_none,Bool.false_eq_true,List.cons_ne_nil]
          exact freshCase h hbad room _ hright
        | some pair =>
          obtain ⟨t,v⟩ := pair
          simp only [hbad,ite_true,hrm,ite_false,h,seen,Option.isSome_some,List.cons_ne_nil,value] at hleft ⊢
          rw [id_run _ _ hleft]
          exact hit t v h hbad room
      · have hrm : unary (T-c.2.1.length)=[] := by simp [unary,Nat.sub_eq_zero_of_le (by omega : T≤c.2.1.length)]
        simp only [hbad,hrm,ite_true] at hleft ⊢
        rw [id_run _ _ hleft]
        simpa only [packet,ContextTape.code,FreshTable.enc,nsWord,hrm] using reject (Or.inr (by omega))
    · simp only [hbad,ite_false,ite_true] at hleft ⊢
      rw [id_run _ _ hleft]
      exact reject (Or.inl hbad)

end Foundations.Cascade.HistoryExecution
