import Definitions.Def_Foundations_ROMNIZK
import Definitions.Def_Foundations_CPACipher

/-! # Adaptive noninteractive zero knowledge with a shared hash (Attack Game 20.3)
Channel zero receives encoded witness-statement pairs. Channel one is the public hash.
Proof requests outside the relation return the empty word in both experiments. The real
prover uses the very same ideal table as the adversary. In the simulated experiment
the simulator controls both ports, retains private state, and receives only the statement
on a valid proof request. -/
namespace Foundations.ROMProofQueryGame
open SigabaNeo ROM

structure Simulator where
  proof : Machine
  oracle : Machine
  initial : Word

def Simulator.cost (s : Simulator) := s.proof.cost+s.oracle.cost+s.initial.length

noncomputable def Simulator.step (M : Machine) (pw arg : Word) : StateT Word PMF Word :=
  fun st => (M.run (encodeTuple [pw,st,arg])).map fun out =>
    match decodeArgs 2 out with
    | some [reply,next] => (reply,next)
    | _ => ([],st)

def Valid (R : SigmaProtocol.Relation) (w y : Word) :=
  ∃ x z, R.encX x=w ∧ R.encY z=y ∧ R.rel x z

noncomputable def proofPort {σ : Type} (R : SigmaProtocol.Relation)
    (k : Word → Word → StateT σ PMF Word) (input : Word) : StateT σ PMF Word :=
  open scoped Classical in
  match decodeArgs 2 input with
  | some [w,y] => if Valid R w y then k w y else pure []
  | _ => pure []

theorem valid_call {σ : Type} (R : SigmaProtocol.Relation) (k : Word → Word → StateT σ PMF Word)
    (x : R.X) (y : R.Y) (xy : R.rel x y) :
    proofPort R k (encodeTuple [R.encX x,R.encY y]) = k (R.encX x) (R.encY y) := by
  have hv : Valid R (R.encX x) (R.encY y) := ⟨x,y,rfl,rfl,xy⟩
  have he : decodeArgs 2 (encodeTuple [R.encX x,R.encY y]) = some [R.encX x,R.encY y] :=
    CPACipher.decodeArgs_encodeTuple [R.encX x,R.encY y]
  simp [proofPort,he,hv]

variable (h : ROM.Params) (R : SigmaProtocol.Relation) (p : NIProof.Params)
  (i : ROMNIProof.Implementation) (s : Simulator)

noncomputable def real (A : Machine 2) :=
  let pw := NIProof.paramsWord R p
  let prover := fun w y => i.out1 h NIProof.Alg.prove pw [w,y]
  (A.runWith (fun q => if q.1=0 then proofPort R prover q.2 else ROM.hash h true q.2)
    pw ROM.empty)

noncomputable def simulated (A : Machine 2) :=
  let pw := NIProof.paramsWord R p
  (A.runWith (fun q => if q.1=0 then
      proofPort R (fun _ y => Simulator.step s.proof pw y) q.2
    else Simulator.step s.oracle pw q.2) pw s.initial)

noncomputable def advantage (A : Machine 2) :=
  |outputsOne (real h R p i A) - outputsOne (simulated R p s A)|

/-- The single niZK adversary used for the two LR bits can be chosen from the two
concrete query clients. This is the factor two in the proof-replacement part of 22.9. -/
theorem two_clients (B : Bool → Machine 2) : ∃ b : Bool,
    |outputsOne (real h R p i (B true)) - outputsOne (real h R p i (B false))| ≤
    |outputsOne (simulated R p s (B true)) - outputsOne (simulated R p s (B false))| +
      2*advantage h R p i s (B b) := by
  let r := fun b => outputsOne (real h R p i (B b))
  let f := fun b => outputsOne (simulated R p s (B b))
  have tri := abs_sub_le (r true) (f true) (r false)
  have tri' := abs_sub_le (f true) (f false) (r false)
  rw [abs_sub_comm (f false) (r false)] at tri'
  by_cases e : |r false-f false| ≤ |r true-f true|
  · exact ⟨true, by change |r true-r false| ≤ |f true-f false|+2*|r true-f true|; linarith⟩
  · exact ⟨false,by change |r true-r false| ≤ |f true-f false|+2*|r false-f false|; linarith⟩

end Foundations.ROMProofQueryGame
