import Definitions.Def_Foundations_FSHVZKResume

/-! # Forwarding the selected adaptive HVZK request to the external challenger
The public tape forwards even malformed or invalid requests. The external
challenger returns an empty word in those cases. A genuine transcript is always
a nonempty triple, which lets the reducer distinguish the two cases without
recognizing the witness relation or inverting its encodings. -/
namespace Foundations.FSHVZKForward
open SigabaNeo Cslib ROM Turing MultiTapeTM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open FSHVZKPackets
def label (w : Word) := unframe (dropFrame w)
noncomputable def finish (w : Word) (s : ROM.State) (a : Word) := if a=[] then ([],s) else post (label w) s (a,true)
noncomputable def direct (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (b : Bool) (w : Word) (s : ROM.State) :=
  (chvzkOracle R p I b (0,w) false).map (fun r => ((finish w s r.1).1,(finish w s r.1).2,r.2))
private theorem decoded {X : Type} (e : X ↪ Word) (w : Word) (x : X) (h : decodeBy e w=some x) : e x=w := by
  unfold decodeBy at h
  split at h
  · rename_i ex;obtain rfl := Option.some.inj h;exact Classical.choose_spec ex
  · contradiction
theorem law (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (b : Bool) (w : Word) (s : ROM.State) :
    direct R p I b w s=(stage R p I h true false (0,w) s).bind (exchange R p I b false) := by
  classical
  have empty : decodeArgs 2 []=none := by
    cases e : decodeArgs 2 [] with
    | none => rfl
    | some xs =>
      obtain ⟨hl,eq⟩ := EtM.decodeArgs_some e
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
      simpa [SigabaNeo.Tape.Prog.encodeTuple_cons,MultiTapeTM.frame] using eq
  have dummy : exchange R p I b false (localJob [] s)=PMF.pure ([],s,false) := by
    simp [exchange,chvzkOracle,empty,localJob,resume]
  simp only [stage,and_self,ite_true]
  cases e : decodeArgs 2 w with
  | none => simp [direct,chvzkOracle,request,e,finish,dummy]
  | some xs =>
    obtain ⟨hl,eq⟩ := EtM.decodeArgs_some e
    obtain ⟨xw,yw,rfl⟩ := List.length_eq_two.mp hl
    cases ex : decodeBy R.encX xw with
    | none => simp [direct,chvzkOracle,request,e,ex,finish,dummy]
    | some x =>
      cases ey : decodeBy R.encY yw with
      | none => simp [direct,chvzkOracle,request,e,ex,ey,finish,dummy]
      | some y =>
        by_cases valid : R.rel x y
        · have xx := decoded _ _ _ ex
          have yy := decoded _ _ _ ey
          obtain rfl := eq
          rw [←xx,←yy] at *
          have nz (t c z : Word) : encodeTuple [t,c,z]≠[] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons,MultiTapeTM.frame]
          have lab : label (encodeTuple [R.encX x,R.encY y])=R.encY y := by simp [label,SigabaNeo.Tape.Prog.encodeTuple_cons]
          simp [direct,chvzkOracle,request,EtM.decodeArgs_pair,decodeBy,valid,exchange,transcript,resume,PMF.map_comp,
            finish,Function.comp_def,nz,lab]
          rfl
        · simp [direct,chvzkOracle,request,e,ex,ey,valid,finish,dummy]
end Foundations.FSHVZKForward
