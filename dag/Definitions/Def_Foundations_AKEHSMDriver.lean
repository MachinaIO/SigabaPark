import Definitions.Def_Foundations_AKEHSMExchange
import Definitions.Def_Foundations_AKEHSMCharges

/-! # Adaptive AKE3 and AKE4 protocol driver with HSM access and compromise
Each live instance keeps its own state between deliveries. The HSM channel
returns the actual user's signature on the supplied word and records its
timestamp, user and input. The communication log omits private HSM accesses.
-/
namespace Foundations.AKEHSMDriver
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEWireCheck AKETwoSessions AKEHSMExchange

structure Host where
  base : Store
  waiting : List (ℕ × Wait) := []
  accesses : List AKEHSMCharges.Access := []

def liftState (s : Host) (r : Event × Store) := (r.1,{s with base:=r.2})

def transition (s : Host) (i : ℕ) (st : Instance) (w : W) (r : Result) : Event × Host :=
  let live := s.waiting.filter (fun row => row.1!=i)
  match r with
  | .abort => liftState {s with waiting:=live} (abort s.base i st w)
  | .done out peer k => liftState {s with waiting:=live} (complete s.base i st w out peer k)
  | .wait out wait =>
    (event (encodeTuple [unary 0,out]),{s with base:=write s.base i st w out 0,waiting:=(i,wait)::live})

abbrev Instruction := AKEHSMInstruction.Cmd (Event × Host)

noncomputable def deliveryPlan (g : Config) (v : Protocol) (error : W) (s : Host) (i : ℕ) (w : W) :
    PMF Instruction :=
  match s.base.sessions[i]? with
  | none => PMF.pure (.plain (PMF.pure (event [],s)))
  | some st => if !st.running then PMF.pure (.plain (PMF.pure (event [],s))) else
    let k := fun r => PMF.pure (transition s i st w r)
    match s.waiting.lookup i with
    | some phase => PMF.pure (.plain ((resume g v s.base.authority.1 st.account phase w).bind k))
    | none => if st.right then
        (preparation g v error s.base.authority.1 st.account w).map (AKEHSMInstruction.follow k)
      else PMF.pure (.plain ((AKEHSMExchange.opening g v st.account).bind k))

noncomputable def hsmPlan (g : Config) (s : Host) (w : W) : Instruction :=
  match fields 2 w with
  | some [id,msg] => match find s.base id with
    | some u => .hsm msg ((Signature.sign g.s g.S u.signing msg).map fun sig =>
        (event sig,{s with accesses:=⟨id,s.base.ticks,msg⟩::s.accesses}))
    | none => .plain (PMF.pure (event [],s))
  | _ => .plain (PMF.pure (event [],s))

noncomputable def plan (g : Config) (v : Protocol) (error : W) (q : Fin 7 × W) (old : Host) : PMF Instruction :=
  let s := {old with base:={old.base with ticks:=old.base.ticks+1}}
  if q.1=3 then match fields 2 q.2 with
    | some [idx,w] => if idx=unary idx.length then deliveryPlan g v error s idx.length w else PMF.pure (.plain (PMF.pure (event [],s)))
    | _ => PMF.pure (.plain (PMF.pure (event [],s)))
  else if q.1=6 then PMF.pure (hsmPlan g s q.2)
  else PMF.pure (.plain ((AKETwoSessions.step g q old.base).map (liftState old)))

noncomputable def step (g : Config) (v : Protocol) (error : W) (q : Fin 7 × W) (old : Host) :=
  (plan g v error q old).bind (AKEHSMInstruction.eval g.e g.E)

noncomputable def driver (g : Config) (v : Protocol) (error : W) : Driver Host where
  init := (Signature.keyGen g.a g.CA).map fun k => {base:={authority:=k}}
  publicInput s := s.base.authority.1
  publicLog s := s.base.log
  exposure s := {AKETwoSessions.exposure s.base with accesses:=s.accesses.map (fun a => (a.user,a.time))}
  clock s := s.base.ticks
  step := step g v error

theorem access (g : Config) (v : Protocol) (error id msg : W) (s : Host) (u : Account)
    (registered : find s.base id=some u) (pf : Partner) (ideal : Bool) (rs : List Record) :
    deliver (driver g v error) pf (uniformWord g.keyLen) hsm ideal (6,encodeTuple [id,msg]) (s,rs)=
      (Signature.sign g.s g.S u.signing msg).map fun z =>
        (z,{s with base:={s.base with ticks:=s.base.ticks+1},accesses:=⟨id,s.base.ticks+1,msg⟩::s.accesses},rs) := by
  have dec : fields 2 (encodeTuple [id,msg])=some [id,msg] := AKEOnlineDriver.parse _
  simp only [deliver,driver,step,plan,show (6:Fin 7)≠3 from by decide,ite_false,ite_true,hsmPlan,dec,PMF.pure_bind]
  have same : find {s.base with ticks:=s.base.ticks+1} id=some u := registered
  simp [same,AKEHSMInstruction.eval,PMF.bind_map,event,Function.comp_def,PMF.bind_pure_comp]
  exact PMF.bind_pure_comp ..

theorem finished (s : Host) (i : ℕ) (st : Instance) (w : W) (r : Result) :
    (transition s i st w r).1.finished.isSome=true ↔ ∃ out peer k,r=.done out peer k := by
  cases r <;> simp [transition,liftState,abort,complete,event]

end Foundations.AKEHSMDriver
