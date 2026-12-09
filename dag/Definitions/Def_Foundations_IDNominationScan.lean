import Definitions.Def_Foundations_IDTerminalState
import Definitions.Def_Foundations_OTSessionLoop
/-! # Re-entrant tape scans for the winning verifier and its chronological index
The first pass keeps the first slot with a framed accepting response. The
second pass keeps the first matching chronological commitment/challenge pair.
A framed index distinguishes index zero from an unsuccessful search. -/
namespace Foundations.IDNominationScan
open SigabaNeo Cslib IDHostCircuit MerkleBounds
open IDNativeOutput (raw)
abbrev Wd := List Bool
structure Cursor where
  todo : Wd
  hit : Wd
  key : Wd
  pos : Wd
def word (s : Cursor) := encodeTuple [s.todo,s.hit,s.key,s.pos]
def step (history : Bool) (s : Cursor) : Cursor :=
  let row := nth 0 s.todo
  let candidate := if history then
    (if row=s.key ∧ s.todo≠[] then encodeTuple [s.pos] else [])
    else if nth 3 row=[] then [] else row
  ⟨Turing.MultiTapeTM.dropFrame s.todo,if s.hit=[] then candidate else s.hit,s.key,s.pos++[true]⟩
noncomputable def wire (history : Bool) : Wire raw :=
  let x := root raw
  let todo := x.atField 0
  let prev := x.atField 1
  let key := x.atField 2
  let pos := x.atField 3
  let row := todo.atField 0
  let nil := literal raw []
  let branch := IDMarkedDispatch.choose
  let newHit := if history then branch todo nil nil (branch row key (tupleW [pos]) nil)
                else branch (row.atField 3) nil nil row
  tupleW [todo.part false,branch prev nil newHit prev,key,pos.cat (literal raw [true])]
theorem one (history : Bool) (N : ℕ) (s : Cursor) (cap : (word s).length≤N) :
    ((wire history).gate N).M.run (word s)=PMF.pure (word (step history s)) := by
  let x : raw.D N := ⟨word s,cap⟩
  have law := (wire history).run N x
  change ((wire history).gate N).M.run (word s)=PMF.pure ((wire history).value N x) at law
  rw [law];apply congrArg PMF.pure
  have rootV : (root raw).value N x=word s := rfl
  have field (j : ℕ) : ((root raw).atField j).value N x=([s.todo,s.hit,s.key,s.pos] : List Wd).getD j [] := by
    simp [value_at,rootV,word,nth_tuple]
  have choose (a b c d : Wire raw) : (IDMarkedDispatch.choose a b c d).value N x=
      (if a.value N x=b.value N x then c.value N x else d.value N x) := rfl
  have cat (a b : Wire raw) : (a.cat b).value N x=a.value N x++b.value N x := rfl
  have tail (a : Wire raw) : (a.part false).value N x=Turing.MultiTapeTM.dropFrame (a.value N x) := rfl
  have lit (w : Wd) : (literal raw w).value N x=w := rfl
  cases history <;> simp only [wire,word,step,tuple_value,List.map_cons,List.map_nil,choose,cat,tail,field,lit,
    value_at,rootV,nth_tuple,Bool.false_eq_true,ite_false,ite_true,List.getD] <;>
    by_cases e : s.todo=[] <;> simp [e,word,nth_tuple,List.getD]
noncomputable def pass (history : Bool) (N r : ℕ) :=
  OTSessionLoop.repeats (((wire history).gate N).M.andThenLin (GlueP.truncMP N)) N r
private theorem clipped (M : Machine) (N : ℕ) (a : Wd) (w : Wd) (hw : w∈((M.andThenLin (GlueP.truncMP N)).run a).support) : w.length≤N := by
  rw [Machine.run_andThenLin,PMF.mem_support_bind_iff] at hw
  obtain ⟨b,_,hw⟩ := hw
  rw [GlueP.run_truncMP,PMF.mem_support_pure_iff] at hw
  subst w;exact IDTerminalState.cutFit .. 
theorem execution (history : Bool) (N r : ℕ) (s : Cursor)
    (fit : ∀ j≤r,(word ((step history)^[j] s)).length≤N) :
    (pass history N r).run (word s)=PMF.pure (word ((step history)^[r] s)) := by
  let M := ((wire history).gate N).M.andThenLin (GlueP.truncMP N)
  have init : (word s).length≤N := fit 0 (Nat.zero_le _)
  rw [pass,OTSessionLoop.run_repeats _ N r (fun a _ w h => clipped _ N a w h) (word s) init]
  change AdaptiveOTSessions.sessions M.run r (word s)=_
  clear init
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    have small := fit 1 (by omega)
    simp only [Function.iterate_one] at small
    simp only [AdaptiveOTSessions.sessions,M,Machine.run_andThenLin,one history N s (fit 0 (by omega)),PMF.pure_bind,
      GlueP.run_truncMP,Glue.cut,if_pos small,PMF.pure_bind]
    rw [Function.iterate_succ_apply]
    apply ih
    intro j hj
    simpa only [Function.iterate_succ_apply] using fit (j+1) (by omega)
attribute [local irreducible] wire
set_option maxRecDepth 2000 in
set_option maxHeartbeats 500000 in
theorem uniform (history : Bool) : ∃ K d : ℕ,∀ N r,(pass history N r).cost≤K*(N+r+1)^d := by
  let z : ℕ × ℕ → ℕ := fun i => i.1+i.2
  have n : Poly z Prod.fst := linear (by intro i;unfold z;omega)
  have r : Poly z Prod.snd := linear (by intro i;unfold z;omega)
  obtain ⟨K,d,F⟩ := (wire history).cost
  have w := ((const K).mul ((n.add (const 1)).pow d)).of_le (f:=fun i => ((wire history).gate i.1).M.cost)
    (fun i => ((wire history).gate i.1).cost.trans (F _))
  have c := ((const _).mul ((((const 3).mul n).add (const 6)).pow 2)).of_le (fun i => GlueP.cost_truncMP i.1)
  have m := (((const 500000).mul w).mul c).of_le (fun i => Machine.cost_andThenLin_le_mul ((wire history).gate i.1).M (GlueP.truncMP i.1))
  obtain ⟨P,e,G⟩ := OTSessionLoop.repeat_poly n r m
  exact ⟨P,e,fun N r => G (N,r)⟩
end Foundations.IDNominationScan
