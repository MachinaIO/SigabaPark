import Definitions.Def_Foundations_FSChallengerRoom

/-! # Information required by the non-pivot ROM proof service
For an arbitrary predicate on words, the Sigma relation interface permits
identity witness and statement encodings and an empty public description. In
both honest-programmed and simulated local phases the nonempty-reply bit
decides that predicate exactly. Two such relations with the same public input
force opposite outputs on one request, for every Sigma implementation.
This identifies the additional relation-dependent interface needed to compile
the non-pivot service from public parameter bytes alone. -/
namespace Foundations.FSAdaptiveRelationInput
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMProgramming FSAdaptiveHybrid
def family (L : Word → Prop) : Relation :=
  ⟨Word,Word,Function.Embedding.refl _,Function.Embedding.refl _,fun x _ => L x,[]⟩
def query (w : Word) : Query := (0,encodeTuple [w,[]])
def present (r : Word × ROM.State) := !r.1.isEmpty
theorem bit (L : Word → Prop) [DecidablePred L] (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (early : Bool) (w : Word) (s : ROM.State) :
    (kernel (family L) p I h early (query w) s).map present=PMF.pure (decide (L w)) := by
  classical
  have de (x : Word) : decodeBy (Function.Embedding.refl Word) x=some x := by
    simpa using (show decodeBy (Function.Embedding.refl Word) ((Function.Embedding.refl Word) x)=some x by simp [decodeBy])
  by_cases yes : L w
  · have rq : request (family L) (query w).2=some (w,[]) := by
      simp [request,query,EtM.decodeArgs_pair,family,de,yes]
    simp only [kernel,query,ite_true,show (0:Fin 2)=0 from rfl] at *
    rw [rq]
    have finish (y : Word) (v : Word × Word) (c : Word) : present (result s y v c)=true := by
      simp [present,result,SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
    have constant {α β : Type} (μ : PMF α) (b : β) : μ.map (fun _ => b)=PMF.pure b := PMF.bind_const ..
    cases early <;> simp [simulated,programmed,PMF.map_bind,PMF.map_comp,Function.comp_def,finish,yes,constant,PMF.bind_const]
  · have rq : request (family L) (query w).2=none := by
      simp [request,query,EtM.decodeArgs_pair,family,de,yes]
    simp [kernel,show (query w).1=0 from rfl,rq,present,yes]

theorem obstruction (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (early : Bool) (w : Word) (s : ROM.State) :
    ¬ ∃ K : Word → Word → PMF Bool, ∀ (L : Word → Prop),
      K (paramsWord (family L) p) (query w).2=(kernel (family L) p I h early (query w) s).map present := by
  rintro ⟨K,eq⟩
  have a := (eq (fun _ => True)).trans (bit (fun _ => True) p I h early w s)
  have b := (eq (fun _ => False)).trans (bit (fun _ => False) p I h early w s)
  have no : (PMF.pure true : PMF Bool)=PMF.pure false := a.symm.trans b
  have mem : true ∈ (PMF.pure false : PMF Bool).support := no ▸ (by simp : true ∈ (PMF.pure true : PMF Bool).support)
  simpa using mem
end Foundations.FSAdaptiveRelationInput
