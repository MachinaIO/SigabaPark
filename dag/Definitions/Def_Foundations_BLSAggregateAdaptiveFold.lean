import Definitions.Def_Foundations_BLSAggregateRecover
import Definitions.Def_Foundations_BLSAggregateSample

/-! # Interleaved aggregate correction, count, and adaptive dictionary access
One submitted row consumes its private hash entries, updates the correction, and increments
the count when selected. The next row receives the resulting dictionary and curve word. -/
namespace Foundations.BLSAggregateAdaptiveFold
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSAggregateROM BLSAggregateClient
open BLSAggregateWire BLSAggregateAccepted
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
abbrev Dict := List (Idx P I × Entry P)
abbrev State := Dict (I:=I) P × Word × ℕ

def select (w : Wire P) := w.honest && w.marked
def count (ws : List (Wire P)) := (ws.filter (select P)).length
theorem count_cons (w : Wire P) (ws : List (Wire P)) :
    count P (w::ws) = (if select P w then 1 else 0)+count P ws := by
  cases h : select P w <;> simp [count,List.filter_cons,h,Nat.add_comm]

variable (D : PMF (Entry P)) (pop : Bool) (pk : Key P) (T : Transfer P)
noncomputable def load (s : Submitted P I) (st : Dict (I:=I) P) :=
  ProbOracleComp.runWith (memoize (fun _ : Idx P I => D)) (loadRow P pop pk s) st
noncomputable def loaded (ss : List (Submitted P I)) (st : Dict (I:=I) P) :=
  ProbOracleComp.runWith (memoize (fun _ : Idx P I => D)) (ss.mapM (loadRow P pop pk)) st

noncomputable def step (s : Submitted P I) (x : State (I:=I) P) : PMF (State (I:=I) P) :=
  (load P D pop pk s x.1).bind fun z => (row P T pop z.1 x.2.1).map
    fun acc => (z.2,acc,x.2.2+(if select P z.1 then 1 else 0))

noncomputable def fold (ss : List (Submitted P I)) (x : State (I:=I) P) :=
  ss.foldlM (fun y s => step P D pop pk T s y) x

theorem fold_law (ss : List (Submitted P I)) (st : Dict (I:=I) P) (acc : Word) (n : ℕ) :
    fold P D pop pk T ss (st,acc,n) = (loaded P D pop pk ss st).bind fun z =>
      (correction P T pop z.1 acc).map fun y => (z.2,y,n+count P z.1) := by
  induction ss generalizing st acc n with
  | nil => simp [fold,loaded,correction,ProbOracleComp.runWith_pure,count]
  | cons s ss ih =>
    simp only [fold,List.foldlM_cons,Probability.PMF.monad_bind_eq_bind,step,PMF.bind_bind,PMF.bind_map]
    change ((load P D pop pk s st).bind fun z => (row P T pop z.1 acc).bind fun y =>
      fold P D pop pk T ss (z.2,y,n+_))=_
    simp_rw [ih]
    simp only [loaded,List.mapM_cons,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
      PMF.bind_bind,PMF.pure_bind]
    apply congrArg (PMF.bind (load P D pop pk s st))
    funext z
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind (loaded P D pop pk ss z.2))
    funext u
    simp only [correction,List.foldlM_cons,Probability.PMF.monad_bind_eq_bind,PMF.map_bind,count_cons,Nat.add_assoc]

noncomputable def finish (code : I ↪ Word) (N : ℕ) (w : Word) (st : Dict (I:=I) P) : PMF Word :=
  match parsed P code pop N w with
  | none => PMF.pure []
  | some (ss,sig) => (fold P D pop pk T ss (st,group P 0,0)).bind fun z =>
      BLSAggregateUnmask.recover P z.2.2 sig z.2.1

theorem finish_law (code : I ↪ Word) (N : ℕ) (w : Word) (st : Dict (I:=I) P) :
    finish P D pop pk T code N w st =
      (ProbOracleComp.runWith (memoize (fun _ : Idx P I => D)) (last P code pop N pk w) st).bind
        (fun r => output P pop T r.1) := by
  unfold finish last
  cases h : parsed P code pop N w with
  | none => simp [ProbOracleComp.runWith_pure,output]
  | some z =>
    obtain ⟨ss,sig⟩ := z
    simp only [Option.some.injEq] 
    rw [fold_law]
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.bind_bind,PMF.bind_map,PMF.pure_bind,
      Nat.zero_add,output,extractWire,Probability.PMF.monad_bind_eq_bind]
    rfl

end Foundations.BLSAggregateAdaptiveFold
