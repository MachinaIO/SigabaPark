import Definitions.Def_Foundations_MACChallengeIDVerificationPort
import Definitions.Def_Foundations_SigChallengeIDSharedOpenPorts
import Definitions.Def_Foundations_ThresholdForwardCall

/-! # Primitive signing and prover-session retirement

The prover response consults the real signing channel exactly on a live
session and a challenge of the selected width. A live session is consumed
even for a wrong-width challenge. Each successful call appends its actual
reply to the primitive signing journal. The compiled forwarding routine
copies the entire primitive reply up to the signer's proven output bound.
-/
namespace Foundations.SigChallengeIDRespondPrimitive
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
abbrev History := List (W × W)
def retired (s : ID.GameState) (i : ℕ) := {s with provers := s.provers.set i none}

noncomputable def slot (q : W) (s : ID.GameState) : Option (ℕ × W) := do
  let [idx,c] ← decodeArgs 2 q | none
  let i ← ID.decodeIndex idx
  let _ ← s.provers.getD i none
  return (i,c)

noncomputable def response {ops : ℕ} (op : Fin ops) (atk : ID.Attack) (n : ℕ) (q : W) (s : ID.GameState) :
    ProbOracleComp (fun _ : Fin ops × W => W) (W × ID.GameState) :=
  if atk.probeProver && !s.impersonating then
    match slot q s with
    | some (i,c) =>
      if c.length=n then (ProbOracleComp.query (op,c)).map (fun z => (z,retired s i))
      else pure ([],retired s i)
    | none => pure ([],s)
  else pure ([],s)

noncomputable def eligible (atk : ID.Attack) (n : ℕ) (q : W) (s : ID.GameState) : Option W :=
  if atk.probeProver && !s.impersonating then
    (slot q s).bind (fun r => if r.2.length=n then some r.2 else none)
  else none

def record (signed : History) (c : Option W) (z : W) := c.elim signed (fun m => signed++[(m,z)])

theorem local_law (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (q : W) (s : ID.GameState) :
    SigChallengeIDSession.handler atk n sig dec (2,q) s =
      if atk.probeProver && !s.impersonating then match slot q s with
      | some (i,c) => (if c.length=n then sig c else PMF.pure []).map (fun z => (z,retired s i))
      | none => PMF.pure ([],s)
      else PMF.pure ([],s) := by
  simp (config:={decide:=true}) only [SigChallengeIDSession.handler,Prod.fst,Prod.snd,ite_false,ite_true]
  split
  · unfold SigChallengeIDSession.prove slot
    cases e : decodeArgs 2 q with
    | none => rfl
    | some xs =>
      rcases xs with _|⟨idx,_|⟨c,_|⟨a,as⟩⟩⟩ <;> try rfl
      cases ei : ID.decodeIndex idx with
      | none => simp [ei]
      | some i => cases et : s.provers.getD i none <;> simp only [ei,et,bind,Option.bind,retired] <;> rfl
  · rfl

theorem paired {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (op : Fin ops)
    (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W) (q : W) (s : ID.GameState)
    (u : U) (update : U → W → W → U) (call : ∀ c,c.length=n → O (op,c) u=(sig c).map (fun z => (z,update u c z))) :
    ProbOracleComp.runWith O (response op atk n q s) u =
      (SigChallengeIDSession.handler atk n sig dec (2,q) s).map (fun x =>
        (x,(eligible atk n q s).elim u (fun c => update u c x.1))) := by
  rw [local_law]
  unfold response eligible
  split
  · cases h : slot q s with
    | none => simp [ProbOracleComp.runWith_pure]
    | some v =>
      obtain ⟨i,c⟩ := v
      by_cases hc : c.length=n
      · simp [hc,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,call c hc,PMF.map_comp,Function.comp_def]
      · simp [hc,ProbOracleComp.runWith_pure]
  · simp [ProbOracleComp.runWith_pure]

theorem signature (q : Signature.Params) (J : Impl Signature.sig) (sk : W) (n : ℕ) (hn : n∈q.msgLens)
    (req : W) (s : ID.GameState) (log : History) (dec : W → W → PMF W) :
    ProbOracleComp.runWith (Signature.signOracle q J none sk) (response 0 ID.Attack.active n req s) log =
      (SigChallengeIDSession.handler ID.Attack.active n (Signature.sign q J sk) dec (2,req) s).map (fun x =>
        (x,record log (eligible ID.Attack.active n req s) x.1)) := by
  apply paired _ _ _ _ _ _ _ _ _ (fun h c z => h++[(c,z)])
  intro c hc
  have ok : Signature.IsMsg q c := show c.length∈q.msgLens by rwa [hc]
  simp [Signature.signOracle,ok]

theorem mac (q : MAC.Params) (J : Impl MAC.sig) (k : W) (n : ℕ) (hn : n∈q.msgLens)
    (req : W) (s : ID.GameState) (log : History) (won : Bool) (dec : W → W → PMF W) :
    ProbOracleComp.runWith (MAC.vqOracle q J k) (response MAC.signOp ID.Attack.weakActive n req s) (log,won) =
      (SigChallengeIDSession.handler ID.Attack.weakActive n (MAC.sign q J k) dec (2,req) s).map (fun x =>
        (x,(record log (eligible ID.Attack.weakActive n req s) x.1,won))) := by
  let upd (u : History × Bool) (c z : W) := (u.1++[(c,z)],u.2)
  rw [paired _ _ _ _ (MAC.sign q J k) dec _ _ _ upd (by
    intro c hc
    have ok : MAC.IsMsg q c := show c.length∈q.msgLens by rwa [hc]
    simp [MAC.vqOracle,ok,upd])]
  congr 1;funext x;cases eligible ID.Attack.weakActive n req s <;> rfl

end Foundations.SigChallengeIDRespondPrimitive
