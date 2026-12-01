import Definitions.Def_Foundations_BLSAggregateBound
import Definitions.Def_Foundations_BLSOnlineLoss

/-! # A single private table for the adaptive aggregate BLS simulator
Marks are indexed by messages, masks by the actual message-hash input, and
possession masks by bare public keys. Signing, both hash ports and final
forgery processing all query the same table. -/
namespace Foundations.BLSAggregateClient
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSSimulation BLSAggregateROM
open BLSAggregateSimulation BLSAggregateAccepted BLSAggregateOutput
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

abbrev Idx (P : Certified.Params) (I : Type) := (Option (Key P) × I) ⊕ Key P
abbrev Client := BLSOnlineReduction.Client (Idx P I) P
abbrev Tab := Idx P I → Entry P

def marks (f : Tab (I:=I) P) (i : I) := (f (.inl (none,i))).1
def masks (f : Tab (I:=I) P) (j : Option (Key P) × I) := (f (.inl j)).2
def pops (f : Tab (I:=I) P) (k : Key P) := (f (.inr k)).2

def sample (pop : Bool) (k : Key P) (i : I) : Client (I:=I) P (Entry P) := do
  let m ← ProbOracleComp.query (.inl (none,i))
  let x ← ProbOracleComp.query (.inl ((if pop then none else some k),i))
  return (m.1,x.2)

def popSample (k : Key P) : Client (I:=I) P (Scalar P) := do
  let x ← ProbOracleComp.query (.inr k)
  return x.2

noncomputable abbrev eval (f : Tab (I:=I) P) {T : Type} (c : Client (I:=I) P T) := BLSOnlineReduction.evaluate P f c

theorem eval_sample (f : Tab (I:=I) P) (pop : Bool) (k : Key P) (i : I) :
    eval P f (sample P pop k i) = PMF.pure (marks P f i,digest P pop (masks P f) k i) := by
  simp [eval,BLSOnlineReduction.evaluate,sample,ProbOracleComp.query,OracleComp.sumHandler,
    OracleComp.evalWith_bind,OracleComp.evalWith_query,marks,digest,masks]

theorem eval_pop (f : Tab (I:=I) P) (k : Key P) : eval P f (popSample P k) = PMF.pure (pops P f k) := by
  simp [eval,BLSOnlineReduction.evaluate,popSample,ProbOracleComp.query,OracleComp.sumHandler,
    OracleComp.evalWith_bind,OracleComp.evalWith_query,pops]

noncomputable def start (pop : Bool) (pk : Key P) (u : BasePoint) : Client (I:=I) P Word := do
  let j ← popSample P pk
  return if pop then encodeTuple [pk.val,P.val.curve.encPoint (P.val.curve.smul j.val u)] else pk.val

def call (pop : Bool) (pk : Key P) (v : BasePoint) (k : Key P) (i : I) : Client (I:=I) P Word := do
  let e ← sample P pop k i
  return hashWord P v ((pop || decide (k=pk)) && e.1) e.2

noncomputable def hash (pop : Bool) (pk : Key P) (v : BasePoint) (w : Word) : Client (I:=I) P Word :=
  if pop then
    match decodeBy code w with
    | some i => call P true pk v pk i
    | none => pure []
  else
    match decodeArgs 2 w with
    | some [u,m] =>
      match readKey P u,decodeBy code m with
      | some k,some i => call P false pk v k i
      | _,_ => pure []
    | _ => pure []

noncomputable def handler (pop : Bool) (Q : ℕ) (pk : Key P) (u v : BasePoint)
    (q : Fin (if pop then 3 else 2) × Word) (s : List I) : Client (I:=I) P (Word × List I) := do
  if q.1.val=0 then
    match decodeBy code q.2 with
    | some i =>
      if s.length<Q then
        let e ← sample P pop pk i
        return (if e.1 then [] else P.val.curve.encPoint (P.val.curve.smul e.2.val u),i::s)
      else return ([],s)
    | none => return ([],s)
  else if q.1.val=1 then
    let z ← hash P code pop pk v q.2
    return (z,s)
  else
    match readKey P q.2 with
    | none => return ([],s)
    | some k =>
      let j ← popSample P k
      return (hashWord P v (decide (k≠pk)) j,s)

abbrev Result := Option (List (BLSAggregateWire.Wire P) × Word)

noncomputable def parsed (pop : Bool) (N : ℕ) (w : Word) : Option (List (Submitted P I) × Word) := do
  let [ks,ms,sig] ← decodeArgs 3 w | none
  let kv ← AggregateSignature.decodeVec ks
  let mv ← AggregateSignature.decodeVec ms
  if kv.length ≠ mv.length ∨ N < kv.length then none else
    let msgs ← mv.mapM (decodeBy code)
    let ss ← rows P pop kv msgs
    return (ss,sig)

noncomputable def loadRow (pop : Bool) (pk : Key P) (s : Submitted P I) : Client (I:=I) P (BLSAggregateWire.Wire P) := do
  let e ← sample P pop s.1.1 s.1.2
  let j ← popSample P s.1.1
  return ⟨decide (s.1.1.val = pk.val),e.1,s.1.1.val,field P e.2,field P j,if pop then s.2 else P.val.g1 0⟩

noncomputable def last (pop : Bool) (N : ℕ) (pk : Key P) (w : Word) : Client (I:=I) P (Result P) :=
  match parsed P code pop N w with
  | none => pure none
  | some (ss,sig) => do
    let rs ← ss.mapM (loadRow P pop pk)
    return some (rs,sig)

noncomputable def play (pop : Bool) (Q : ℕ) (pk : Key P) (u v : BasePoint)
    (A : Machine (if pop then 3 else 2)) (x : Word) : Client (I:=I) P (Word × List I) :=
  (OracleComp.interpret (m:=StateT (List I) (Client (I:=I) P))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (handler P code pop Q pk u v)) (A.machine.runOracle A.time x)).run []

noncomputable def client (pop : Bool) (Q N : ℕ) (pk : Key P) (u v : BasePoint)
    (A : Machine (if pop then 3 else 2)) : Client (I:=I) P (Result P) := do
  let x ← start P pop pk u
  let (w,_) ← play P code pop Q pk u v A x
  last P code pop N pk w

noncomputable def output (pop : Bool) (T : Transfer P) : Result P → PMF Word
  | none => PMF.pure []
  | some (rs,sig) => BLSAggregateWire.extractWire P T pop rs sig

end Foundations.BLSAggregateClient
