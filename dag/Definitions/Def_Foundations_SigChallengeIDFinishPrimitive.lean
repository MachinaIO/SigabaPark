import Definitions.Def_Foundations_SigChallengeIDRespondPrimitive

/-! # Verifier-finish calls and the primitive win journal

A valid completion consumes its live row regardless of the decision. The first
accepted impersonation saves the challenge and submitted response. The MAC
variant consults the actual verification-with-queries challenger and preserves
its signing history and win bit, including when the submitted tag was signed
previously. Signature verification uses the public key.
-/
namespace Foundations.SigChallengeIDFinishPrimitive
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDRespondPrimitive (History)
abbrev Saved := Option (W × W)
abbrev Entry := ℕ × W × Bool × W

noncomputable def entry (req : W) (s : ID.GameState) : Option Entry := do
  let [idx,z] ← decodeArgs 2 req | none
  let i ← ID.decodeIndex idx
  let (c,attempt) ← s.verifiers.getD i none
  return (i,c,attempt,z)

def done (s : ID.GameState) (saved : Saved) (v : Entry) (ok : Bool) : W × ID.GameState × Saved :=
  let (i,c,a,z) := v
  (encBit ok,{s with verifiers := s.verifiers.set i none,won := s.won || (a && ok)},
    if !s.won && a && ok then some (c,z) else saved)

noncomputable def terminal (route : W → W → PMF W) (req : W) (s : ID.GameState) (saved : Saved) :
    PMF (W × ID.GameState × Saved) :=
  match entry req s with
  | none => PMF.pure ([],s,saved)
  | some v => (route v.2.1 v.2.2.2).map (fun a => done s saved v (a==encBit true))

theorem reference (route : W → W → PMF W) (req : W) (s : ID.GameState) (saved : Saved) :
    terminal route req s saved=(SigChallengeIDSession.finish route req s).map fun r =>
      (r.1,r.2,if !s.won && r.2.won then SigChallengeIDExtraction.pending req s else saved) := by
  unfold terminal entry SigChallengeIDSession.finish SigChallengeIDExtraction.pending
  cases e : decodeArgs 2 req with
  | none => simp [e,bind,Option.bind]
  | some xs =>
    rcases xs with _|⟨i,_|⟨z,_|⟨a,as⟩⟩⟩ <;> simp [bind,Option.bind,e]
    cases ei : ID.decodeIndex i with
    | none => simp [ei]
    | some j =>
      cases et : s.verifiers[j]?.getD none with
      | none => simp [et,ei]
      | some p =>
        obtain ⟨c,b⟩ := p
        simp only [et,ei,PMF.map_comp,Function.comp_def]
        congr 1; funext r
        cases h₁ : s.won <;> cases b <;> cases h₂ : r==encBit true <;> simp_all [done,bind,Option.bind]

noncomputable def mac (p : ID.Params) (keyLen B : ℕ) (log : History) (req : W) (s : ID.GameState) (saved : Saved) :
    ProbOracleComp (fun _ : Fin 2 × W => W) (W × ID.GameState × Saved) :=
  match entry req s with
  | none => pure ([],s,saved)
  | some v => (MACChallengeIDVerificationPort.route p keyLen B log v.2.1 v.2.2.2).map
      (fun a => done s saved v (a==encBit true))

theorem member (req : W) (s : ID.GameState) (v : Entry) (h : entry req s=some v) :
    some (v.2.1,v.2.2.1) ∈ s.verifiers := by
  unfold entry at h
  cases eq : decodeArgs 2 req with
  | none => simp [eq] at h
  | some xs =>
    rcases xs with _|⟨i,_|⟨z,_|⟨a,as⟩⟩⟩ <;> simp [eq,bind,Option.bind] at h
    cases ei : ID.decodeIndex i with
    | none => simp [ei] at h
    | some j =>
      cases et : s.verifiers[j]?.getD none with
      | none => simp [et,ei] at h
      | some pair =>
        obtain ⟨c,b⟩ := pair
        simp [et,ei] at h
        subst v
        cases he : s.verifiers[j]? with
        | none => simp [he] at et
        | some x => exact List.mem_of_getElem? (he.trans (congrArg some (by simpa [he] using et)))

theorem mac_law (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen)
    (req : W) (s : ID.GameState) (sane : SigChallengeIDSessionInvariant.valid n s) (saved : Saved)
    (log : History) (stored : ∀ r ∈ log,r.2 ∈ (MAC.sign q J k r.1).support) (won : Bool) :
    let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ProbOracleComp.runWith (MAC.vqOracle q J k) (mac p q.keyLen B log req s saved) (log,won) =
      match entry req s with
      | none => PMF.pure (([],s,saved),(log,won))
      | some v => (ID.verify2 p (SigChallengeIDActiveCalls.mac p q J n) k v.2.1 v.2.2.2).map fun out =>
        let ok := out==encBit true
        (done s saved v ok,(log,won || (decide ((v.2.1,v.2.2.2)∉log) && ok))) := by
  intro B
  unfold mac
  split
  · exact ProbOracleComp.runWith_pure ..
  · rename_i v ev
    have len := (sane.1 _ _ (member req s v ev)).1
    change ProbOracleComp.runWith _ ((fun a => done s saved v (a==encBit true)) <$>
      MACChallengeIDVerificationPort.route p q.keyLen B log v.2.1 v.2.2.2) (log,won)=_
    rw [ProbOracleComp.runWith_map,MACChallengeIDVerificationPort.law p q J corr n hn k _ _ hk len log stored won,PMF.map_comp]
    congr 1;funext out;cases ok : out==encBit true <;> simp only [Function.comp_apply,ok] <;> rfl

end Foundations.SigChallengeIDFinishPrimitive
