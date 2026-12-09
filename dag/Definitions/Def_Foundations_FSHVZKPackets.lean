import Definitions.Def_Foundations_FSAdaptiveMachine

/-! # Single external call protocol for adaptive computational HVZK in the ROM
The prepare stage computes ordinary local answers or forms the one valid
transcript request. Every other exchange sends the empty malformed request,
which preserves the external challenger's history. The resume stage needs
only the saved label or answer, saved ROM, and incoming transcript. -/
namespace Foundations.FSHVZKPackets
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational FSAdaptiveHybrid FSOneShotTest
abbrev Job := Word × Bool × Word × ROM.State
def localJob (a : Word) (s : ROM.State) : Job := ([],false,a,s)
def transcript (q y : Word) (s : ROM.State) : Job := (q,true,y,s)
noncomputable def resume (j : Job) (a : Word) := if j.2.1 then post j.2.2.1 j.2.2.2 (a,false) else (j.2.2.1,j.2.2.2)
variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
noncomputable def stage (sel early : Bool) (q : Query) (s : ROM.State) : PMF Job :=
  if q.1=0 ∧ sel=true then match request R q.2 with
    | none => PMF.pure (localJob [] s)
    | some (x,y) => PMF.pure (transcript (encodeTuple [R.encX x,R.encY y]) (R.encY y) s)
  else (kernel R p I h early q s).map fun r => localJob r.1 r.2

noncomputable def prepare (q : Query) (s : ROM.State) : PMF Job :=
  match q.2.reverse with
  | after :: pivot :: data => stage R p I h pivot (!after && !pivot) (q.1,data.reverse) s
  | _ => PMF.pure (localJob [] s)

private theorem empty_call (b u : Bool) : chvzkOracle R p I b (0,[]) u=PMF.pure ([],u) := by
  have e : decodeArgs 2 []=none := by
    cases h : decodeArgs 2 [] with
    | none => rfl
    | some xs =>
      have v := EtM.decodeArgs_some h
      cases xs with
      | nil => simp at v
      | cons x xs => simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at v
  cases u <;> simp [chvzkOracle,e]

noncomputable def exchange (b u : Bool) (j : Job) :=
  (chvzkOracle R p I b (0,j.1) u).map fun a => ((resume j a.1).1,(resume j a.1).2,a.2)

private theorem pure_local (b u : Bool) (w : Word) (s : ROM.State) :
    exchange R p I b u (localJob w s)=PMF.pure (w,s,u) := by
  simp [exchange,localJob,empty_call,resume]

theorem law (b : Bool) (q : Query) (s : ROM.State) (u : Bool) :
    (prepare R p I h q s).bind (exchange R p I b u)=FSHVZKDispatch.service R p I h b q (s,u) := by
  unfold prepare FSHVZKDispatch.service
  generalize q.2.reverse=xs
  cases xs with
  | nil => simp [pure_local]
  | cons a xs =>
    cases xs with
    | nil => simp [pure_local]
    | cons c xs =>
      change (stage R p I h c (!a && !c) (q.1,xs.reverse) s).bind _=
        FSHVZKDispatch.response R p I h b c (!a && !c) (q.1,xs.reverse) (s,u)
      unfold stage FSHVZKDispatch.response
      by_cases hit : q.1=0 ∧ c=true <;> simp only [hit,ite_true,ite_false]
      · generalize request R xs.reverse=v
        cases v with
        | none => simp [pure_local]
        | some xy => rcases xy with ⟨x,y⟩;simp only [and_self,ite_true,PMF.pure_bind];rfl
      · simp only [PMF.bind_map,Function.comp_def,pure_local,PMF.map,PMF.bind_bind,PMF.pure_bind]
end Foundations.FSHVZKPackets
