import Definitions.Def_Foundations_AKEROMConfirmation
import Definitions.Def_Foundations_AKEGameProjection

/-! # Adaptive shared ROM after planting a Chapter 21 DH transcript
The table is split at a fixed transcript after its first honest hash. A
separate suffix holds the older table; later fresh entries prepend to a
prefix. This preserves the order of entries exactly. Public and private
queries to the target return the planted blocks, while every off-target
reply is computed independently of their value.
-/
namespace Foundations.AKEROMTargetHost
open SigabaNeo Cslib AKEPartner

structure History where
  newer : ROM.Table := []
  before : ROM.State
  publicLog : List W
  schemeLog : List W

def start (s : ROM.State) (target : W) : History :=
  ⟨[],s,s.publicLog,target::s.schemeLog⟩
def realize (x v : W) (s : History) : ROM.State :=
  ⟨s.newer++(x,v)::s.before.table,s.schemeLog,s.publicLog⟩
def unplanted (s : History) := s.newer++s.before.table
def mark (pub : Bool) (q : W) (s : History) :=
  if pub then {s with publicLog:=q::s.publicLog} else {s with schemeLog:=q::s.schemeLog}

noncomputable def step (p : ROM.Params) (x v : W) (pub : Bool) (q : W) (s : History) :=
  let t := mark pub q s
  if q.length>p.maxInput then PMF.pure ([],t) else
  if q=x then PMF.pure (v,t) else match (unplanted s).lookup q with
    | some w => PMF.pure (w,t)
    | none => (uniformWord p.outLen).map fun w => (w,{t with newer:=(q,w)::s.newer})

def Good (x : W) (s : History) := s.newer.lookup x=none

theorem invariant (p : ROM.Params) (x v : W) (pub : Bool) (q : W) (s : History) (good : Good x s)
    (r : W × History) (h : r∈(step p x v pub q s).support) : Good x r.2 := by
  have mark' : (mark pub q s).newer=s.newer := by cases pub <;> rfl
  unfold step at h
  repeat' first | split at h | (rw [PMF.mem_support_pure_iff] at h;subst r;simpa only [Good,mark'] using good)
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  simpa [Good,List.lookup,beq_eq_false_iff_ne.mpr (by assumption : q≠x).symm] using good

theorem kernel (p : ROM.Params) (x v : W) (pub : Bool) (q : W) (s : History) (good : Good x s) :
    (step p x v pub q s).map (fun r => (r.1,realize x v r.2))=ROM.hash p pub q (realize x v s) := by
  have marked : realize x v (mark pub q s)=ROM.record pub (realize x v s) q := by cases pub <;> rfl
  by_cases size : q.length≤p.maxInput
  · by_cases eq : q=x
    · subst q
      have hh : (realize x v s).table.lookup x=some v := by unfold Good at good; simp [realize,List.lookup_append,good,List.lookup]
      simp [step,not_lt_of_ge size,ROM.hash_hit p pub x v _ size hh,marked]
    · have entry : (realize x v s).table.lookup q=(unplanted s).lookup q := by
        simp [realize,unplanted,List.lookup_append,List.lookup,beq_eq_false_iff_ne.mpr eq]
      cases found : (unplanted s).lookup q with
      | some w => simp [step,not_lt_of_ge size,eq,found,ROM.hash_hit p pub q w _ size (entry.trans found),marked]
      | none =>
        simp only [step,not_lt_of_ge size,ite_false,eq,found,PMF.map_comp,ROM.hash_fresh p pub q _ size (entry.trans found)]
        cases pub <;> rfl
  · cases pub <;> simp [step,ROM.hash,size,lt_of_not_ge size,marked]

theorem adaptive (p : ROM.Params) (x v : W) (A : Machine 2) (input : W) (s : ROM.State) :
    (A.runWith (fun q t => step p x v (q.1==1) q.2 t) input (start s x)).map
      (fun r => (r.1,realize x v r.2)) =
      A.runWith (fun q t => ROM.hash p (q.1==1) q.2 t) input (ROM.program (ROM.record false s x) x v) := by
  symm
  apply SchnorrID.runWith_stateMap_inv _ _ (realize x v) (Good x) _ _ (A.machine.runOracle A.time input) (start s x)
  · rfl
  · intro q t ht; exact (kernel p x v _ _ t ht).symm
  · intro q t ht r hr;exact invariant p x v _ _ t ht r hr

end Foundations.AKEROMTargetHost
