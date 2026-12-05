import Definitions.Def_Foundations_FSPhaseDispatch
import Definitions.Def_Foundations_FSOneShotTest
import Definitions.Def_Foundations_FSIndexTape

/-! # Adaptive computational-HVZK proof routing in the random-oracle model
A clocked native guest tags proof submissions before the pivot, at the pivot,
and after it. The service needs only the shared ROM state and the actual
one-use challenger's consumed bit. The host has no query counter or hidden
slot parameter. Malformed proof calls still advance the tape's control. -/
namespace Foundations.FSHVZKDispatch
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open FSAdaptiveHybrid FSOneShotTest FSPhaseDispatch
open scoped ENNReal

variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)

noncomputable def response (b selected before : Bool) (q : Query) (s : ROM.State × Bool) : PMF (Word × ROM.State × Bool) :=
  if q.1=0 ∧ selected=true then
    match request R q.2 with
    | none => PMF.pure ([],s)
    | some (x,y) => (chvzkOracle R p I b (0,encodeTuple [R.encX x,R.encY y]) s.2).map fun r =>
      let v := post (R.encY y) s.1 r
      (v.1,v.2,r.2)
  else (kernel R p I h before q s.1).map fun v => (v.1,v.2,s.2)

noncomputable def service (b : Bool) (q : Query) (s : ROM.State × Bool) :=
  match q.2.reverse with
  | after :: pivot :: data => response R p I h b pivot (!after && !pivot) (q.1,data.reverse) s
  | _ => PMF.pure ([],s)

theorem wire (b : Bool) {j : ℕ} (r : Fin (j+2)) (q : Query) (s : ROM.State × Bool) :
    service R p I h b (q.1,q.2++tag r) s=response R p I h b (decide (r.val=1))
      (!decide (r.val=0) && !decide (r.val=1)) q s := by simp [service,tag]

def left (j count : ℕ) : Fin (j+2) := ⟨j+1-count,by omega⟩
def project (j : ℕ) (s : S × Bool) := (left j s.1.1,s.1.2,s.2)

theorem step (b : Bool) (j : ℕ) (q : Query) (s : S × Bool) :
    (live R p I h b j q s).map (Prod.map id (project j)) =
      host j 0 (service R p I h b) q (project j s) := by
  have sel : decide ((left j s.1.1).val=1)=decide (s.1.1=j) := by
    have eq : ((left j s.1.1).val=1) ↔ s.1.1=j := by change j+1-s.1.1=1 ↔ _;omega
    by_cases hit : s.1.1=j
    · exact (decide_eq_true (eq.mpr hit)).trans (decide_eq_true hit).symm
    · exact (decide_eq_false (mt eq.mp hit)).trans (decide_eq_false hit).symm
  have early : (!decide ((left j s.1.1).val=0) && !decide ((left j s.1.1).val=1))=decide (s.1.1<j) := by
    change (!decide (j+1-s.1.1=0) && !decide (j+1-s.1.1=1))=_
    by_cases h0 : j+1-s.1.1=0 <;> by_cases h1 : j+1-s.1.1=1 <;> by_cases h2 : s.1.1<j <;> simp_all <;> omega
  have nr : next 0 q.1 (left j s.1.1)=left j (s.1.1+proofCost q) := by
    apply Fin.ext;by_cases op : q.1=0 <;> simp [next,FSMarkedTape.down,left,proofCost,op] <;> omega
  change (live _ _ _ _ _ _ _ _).map _=(service R p I h b (q.1,q.2++tag (left j s.1.1)) (s.1.2,s.2)).map _
  rw [wire,early,sel];simp only [response,live,decide_eq_true_eq]
  by_cases pivot : q.1=0 ∧ s.1.1=j
  · have nr0 : next 0 0 (left j s.1.1)=left j (s.1.1+proofCost q) := pivot.1 ▸ nr
    simp only [pivot,ite_true]
    generalize request R q.2=req
    cases req with
    | none => simp only [PMF.pure_map,project,push,tick,Prod.map_apply,id_eq,nr,and_self,ite_true,nr0] <;> try rfl
    | some xy => rcases xy with ⟨x,y⟩;simp only [PMF.map_comp,Function.comp_def,project,push,tick,Prod.map_apply,id_eq,nr,and_self,ite_true,nr0] <;> try rfl
  · simp only [pivot,ite_false];simp only [PMF.map_comp,Function.comp_def,project,push,tick,Prod.map_apply,id_eq,nr] <;> try rfl

noncomputable def run (b : Bool) (j : ℕ) (A : Machine 2) (w : Word) :=
  ((FSPhaseDispatch.machine j 0 A).runWith (service R p I h b) w (empty,false)).map fun r => decide (r.1=[true])

theorem fixed (b : Bool) (j : ℕ) (A : Machine 2) (w : Word) :
    run R p I h b j A w=(A.runWith (live R p I h b j) w ((0,empty),false)).map fun r => decide (r.1=[true]) := by
  have eq := ProbOracleComp.runWith_map_state _ _ _ (step R p I h b j) (A.machine.runOracle A.time w) ((0,empty),false)
  unfold run
  rw [FSPhaseDispatch.law]
  change ((ProbOracleComp.runWith _ _ (project j ((0,empty),false))).map _).map _=_
  rw [← eq,PMF.map_comp,PMF.map_comp];rfl

noncomputable def game (b : Bool) (k : ℕ) (A : Machine 2) (w : Word) :=
  ((FSIndexTape.machine k).run []).bind fun s => run R p I h b (BitString.binaryValue s) A w

theorem same (b : Bool) (k : ℕ) (A : Machine 2) (w : Word) :
    game R p I h b k A w=uniformTest R p I h A w k b := by
  rw [← FSOneShotTest.same];unfold game oneShot
  rw [FSIndexTape.law]
  have eq := congrArg (fun D => PMF.bind D (fun i => run R p I h b i A w)) (BitString.uniformList_binaryValue k)
  simpa only [PMF.bind_map,Function.comp_def,uniformWord,fixed] using eq
end Foundations.FSHVZKDispatch
