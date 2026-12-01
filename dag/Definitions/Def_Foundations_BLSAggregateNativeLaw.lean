import Definitions.Def_Foundations_BLSAggregateGameLaw
import Definitions.Def_Foundations_BLSAggregatePhysicalLaw
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
noncomputable def nativeTail (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (a b : Scalar P)
    (v : Word × BLSAggregateSample.Dict (I:=I) P) :=
  (A.runWith (BLSAggregateHost.guarded P code pop Q t (key P a) a b) v.1 (A.time,[],v.2)).bind fun z =>
    (stages P code K R T pop Q t L M A).finish.run (encodeTuple [z.1,BLSAggregateHost.E P code a b (key P a) v.1 Q z.2])
noncomputable def after {ports : ℕ} (r : BLSClosedDriver.Stages ports) (A : Machine ports) :=
  let c := BLSClosedDriver.core r A
  c.andThenLin ((LamportPostU.unpack c.time).andThenLin r.finish)
theorem splice {ports : ℕ} {V : Type} (r : BLSClosedDriver.Stages ports) (A : Machine ports) (w : Word)
    (d : PMF V) (encode : V → Word) (tail : V → PMF Word) (setup : r.setup.run w=d.map encode)
    (cont : ∀ v∈d.support,(after r A).run (encode v)=tail v) :
    (BLSClosedDriver.machine r A).run w=d.bind tail := by
  change (r.setup.andThenLin (after r A)).run w=_
  rw [Machine.run_andThenLin,setup,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  exact cont
theorem nativeLaw (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (a b : Scalar P) (bound : ∀ i,(code i).length≤L) :
    (machine P code K R T pop Q t L M A).run (P.val.g1 a.val++P.val.g2 a.val++P.val.g1 b.val) =
    (startLaw (I:=I) P pop Q t a).bind (nativeTail P code K R T pop Q t L M A a b) := by
  let pk := key P a
  let g := A.time
  let r := stages P code K R T pop Q t L M A
  let D := ProbOracleComp.runWith (BLSAggregateSample.read (I:=I) P Q t) (start P pop pk (point P a.val)) []
  let init := fun v : Word × BLSAggregateSample.Dict (I:=I) P => (g,(([] : List I),v.2))
  let E := fun x => BLSAggregateHost.E P code a b pk x Q
  have setup : r.setup.run (P.val.g1 a.val++P.val.g2 a.val++P.val.g1 b.val) = D.map (fun i => E i.1 (init i)) := by
    rw [show r.setup=BLSAccess.setup g (BLSAggregateSetup.machine P pop Q t L) from rfl,BLSAggregateAccess.setup_law,
      BLSAggregateSetup.run P code pop Q t L a b bound,PMF.map_comp]
    rfl
  apply splice r A _ D (fun v => E v.1 (init v)) (nativeTail P code K R T pop Q t L M A a b) setup
  intro v hv
  have H := BLSAggregateHost.initial P pop Q t pk a v hv
  have initial : BLSAggregateHost.inv P g (init v) := ⟨le_rfl,by have := H.2;change 2*g+v.2.length≤2*g+1;omega⟩
  exact physicalLaw P code K R T pop Q t L M A bound pk a b v.1 (init v) H.1 initial
end Foundations.BLSClosedAggregate
