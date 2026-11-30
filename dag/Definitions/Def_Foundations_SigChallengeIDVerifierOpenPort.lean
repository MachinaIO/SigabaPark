import Definitions.Def_Foundations_SigChallengeIDJournalAllocate

/-! # The complete verifier-open port for both active identification games

For weak-active MAC identification the verifier accepts every opening. In
active signature identification it accepts the first impersonation attempt.
The shared reachable-state invariant proves these dispatch rules coincide
with the actual game, including its pending-attempt test. A successful open
samples its challenge, appends a live row, updates the attempt flag, and
returns its index and challenge. The full packet and query survive rejection.
-/
namespace Foundations.SigChallengeIDVerifierOpenPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDVerifierJournal (journal Row)
open SigChallengeIDJournalFrame (outer staged word unpack put)
open SigChallengeIDSessionInvariant (valid)
def active (weak : Bool) := if weak then ID.Attack.weakActive else ID.Attack.active
def spent (s : ID.GameState) := !(s.attempts==0)
def packet (vk saved : W) (s : ID.GameState) :=
  word s.impersonating (spent s) vk saved (journal s.verifiers) (bits s.provers)
def next (s : ID.GameState) (c : W) : ID.GameState :=
  {s with verifiers := s.verifiers++[some (c,s.impersonating)], attempts := if s.impersonating then s.attempts+1 else s.attempts}

def allowed (weak p t : Bool) := weak || (p && !t)

theorem perm (weak : Bool) (s : ID.GameState) (n : ℕ) (h : valid n s) :
    ID.mayOpenVerifier (active weak) s=allowed weak s.impersonating (spent s) := by
  cases weak
  · simpa [active,allowed,spent] using (SigChallengeIDSessionInvariant.guards n s h).2
  · exact (SigChallengeIDSessionInvariant.guards n s h).1

def mark (p : Bool) : Prog 12 := if p then .prim (.clear 6) ⨾ .prim (.snoc 6 true) else Prog.nop 1
def draw (p : Bool) (n B : ℕ) : Prog 12 := SigChallengeIDJournalAllocate.program p n B ⨾ mark p
def gate (weak : Bool) (n B : ℕ) : Prog 12 :=
  .ifBit 11 (if weak then draw true n B else .ifBit 6 (Prog.nop 1) (draw true n B))
    (if weak then draw false n B else Prog.nop 1)
def program (weak : Bool) (n B : ℕ) := unpack B ⨾ gate weak n B ⨾ put B

theorem mark_law (q a : W) (p t : Bool) (v s j l : W) :
    (mark p).law (staged q a p t v s j l)=PMF.pure (staged q a p (p||t) v s j l) := by
  rw [law_eq_run_of_coinFree _ (show (mark p).CoinFree by cases p <;> rfl)]
  congr 1;funext i;cases p <;> fin_cases i <;> simp [mark,run_seq,run_prim,Prim.apply,run_nop,staged,GlueP.ld,GlueP.updApp]

theorem draw_law (p t : Bool) (n B : ℕ) (q v s l : W) (xs : List Row) (h : xs.length≤B) :
    (draw p n B).law (staged q [] p t v s (journal xs) l)=(uniformWord n).map (fun c =>
      staged q (encodeTuple [unary xs.length,c]) p (p||t) v s (journal (xs++[some (c,p)])) l) := by
  rw [draw,law_seq,SigChallengeIDJournalAllocate.law _ _ _ _ _ _ _ _ _ h,PMF.bind_map]
  change (uniformWord n).bind _=(uniformWord n).bind _
  congr 1;funext c;exact mark_law ..

theorem gate_law (weak p t : Bool) (n B : ℕ) (q v s l : W) (xs : List Row) (h : xs.length≤B) :
    (gate weak n B).law (staged q [] p t v s (journal xs) l)=
      if allowed weak p t then (uniformWord n).map (fun c =>
        staged q (encodeTuple [unary xs.length,c]) p (p||t) v s (journal (xs++[some (c,p)])) l)
      else PMF.pure (staged q [] p t v s (journal xs) l) := by
  cases weak <;> cases p <;> cases t <;> simp [gate,law_ifBit,allowed,staged,GlueP.ld,GlueP.updApp,
    law_eq_run_of_coinFree (Prog.nop (1:Fin 12)) rfl,run_nop] <;>
    exact draw_law _ _ _ _ _ _ _ _ _ h

theorem next_spent (s : ID.GameState) (c : W) : spent (next s c)=(s.impersonating||spent s) := by
  cases H : s.impersonating <;> simp [spent,next,H]

theorem journal_grow (xs : List Row) (p : Bool) (c : W) :
    (journal (xs++[some (c,p)])).length=(journal xs).length+2*c.length+5 := by
  simp [journal,SigChallengeIDVerifierJournal.row,unary];omega

noncomputable def reply (weak : Bool) (n : ℕ) (s : ID.GameState) : PMF (W × ID.GameState) :=
  if allowed weak s.impersonating (spent s) then (uniformWord n).map fun c => (encodeTuple [unary s.verifiers.length,c],next s c)
  else PMF.pure ([],s)

theorem sim (weak : Bool) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W) (q : W) (s : ID.GameState) (h : valid n s) :
    SigChallengeIDSession.handler (active weak) n sig dec (4,q) s=reply weak n s := by
  simp [SigChallengeIDSession.handler,perm weak s n h,reply,next]

theorem law (weak : Bool) (n B : ℕ) (q vk saved : W) (s : ID.GameState)
    (hv : vk.length≤B) (hs : saved.length≤B) (hl : s.provers.length≤B) (hx : s.verifiers.length≤B)
    (hj : (journal s.verifiers).length+2*n+6≤B) :
    (program weak n B).law (outer q [] (packet vk saved s)) =
      (reply weak n s).map (fun r => outer q r.1 (packet vk saved r.2)) := by
  unfold program packet
  rw [law_seq,law_eq_run_of_coinFree _ (SigChallengeIDJournalFrame.unpack_shape B).2,
    SigChallengeIDJournalFrame.unpack_run _ _ _ _ _ _ _ _ hv hs (by omega),PMF.pure_bind,
    law_seq,gate_law _ _ _ _ _ _ _ _ _ _ hx]
  unfold reply
  split
  · rw [PMF.bind_map,PMF.map_comp]
    change (uniformWord n).bind _=(uniformWord n).bind _
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    rw [Function.comp_apply,law_eq_run_of_coinFree _ (SigChallengeIDJournalFrame.put_shape B).2,
      SigChallengeIDJournalFrame.put_run _ _ _ _ _ _ _ _ _ hv hs (by
        rw [journal_grow,BitString.length_of_mem_support_uniformList hc];omega) (by simpa [bits] using hl)]
    simp only [Function.comp_apply,next_spent];rfl
  · rw [PMF.pure_bind,PMF.pure_map,law_eq_run_of_coinFree _ (SigChallengeIDJournalFrame.put_shape B).2,
      SigChallengeIDJournalFrame.put_run _ _ _ _ _ _ _ _ _ hv hs (by omega) (by simpa [bits] using hl)]

theorem draw_shape (p : Bool) (n B : ℕ) : (draw p n B).LoopFree := by
  exact ⟨SigChallengeIDJournalAllocate.shape ..,by cases p <;> simp [mark,LoopFree,Prog.nop]⟩

theorem shape (weak : Bool) (n B : ℕ) : (program weak n B).LoopFree := by
  refine ⟨(SigChallengeIDJournalFrame.unpack_shape B).1,?_,(SigChallengeIDJournalFrame.put_shape B).1⟩
  cases weak <;> simp [gate,LoopFree,Prog.nop,draw_shape]

theorem size (weak : Bool) (n B : ℕ) : (program weak n B).pcount≤120*(n+B+3) := by
  have f := SigChallengeIDJournalFrame.count B
  have a := SigChallengeIDJournalAllocate.size true n B
  have b := SigChallengeIDJournalAllocate.size false n B
  cases weak <;> simp [program,gate,draw,mark,pcount,Prog.nop] <;> omega

noncomputable def routine (ops : ℕ) (weak : Bool) (n B T : ℕ) : Relay.FwdRoutine 12 ops :=
  let P := program weak n B
  fwdF (liftOps (ops':=ops) (XProg.prog P).compile) (RejectionForward.work P.pcount T)

theorem resources (ops : ℕ) (weak : Bool) (n B T : ℕ) :
    let count := 120*(n+B+3)
    (routine ops weak n B T).time≤RejectionForward.work count T ∧
      Fintype.card (routine ops weak n B T).State≤60*count := by
  intro count
  have h := size weak n B
  refine ⟨Nat.mul_le_mul h (by dsimp [count];omega),?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (shape ..)).trans (Nat.mul_le_mul_left _ h)

theorem forwards {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (weak : Bool) (n B T : ℕ)
    (q vk saved : W) (s : ID.GameState) (sig : W → PMF W) (dec : W → W → PMF W)
    (ok : valid n s) (hq : q.length≤T) (ht : (packet vk saved s).length≤T)
    (hv : vk.length≤B) (hs : saved.length≤B) (hl : s.provers.length≤B) (hx : s.verifiers.length≤B)
    (hj : (journal s.verifiers).length+2*n+6≤B) :
    Relay.FwdRuns O (routine ops weak n B T) (outer q [] (packet vk saved s))
      (fun u => (SigChallengeIDSession.handler (active weak) n sig dec (4,q) s).map (fun r =>
        (outer q r.1 (packet vk saved r.2),u))) := by
  let P := program weak n B
  let v := outer q [] (packet vk saved s)
  have fit : Fits v (fun _ => T) := by intro i;fin_cases i <;> simp_all [v,outer,Inline.layout]
  have h := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ (shape ..)) (fun _ => T))
  have cert := h.mono (show (XProg.prog P).timeBoundT (fun _ => T)≤RejectionForward.work P.pcount T from
    timeBoundT_le_pcount P (shape ..) _ (fun _ => le_refl T)) (P':=fun x => x=v) (fun _ e => e ▸ fit)
  have hh := fwdRuns_of_sruns O _ _ cert v rfl
  have eq := law weak n B q vk saved s hv hs hl hx hj
  unfold Prog.law at eq
  simpa only [routine,XProg.denote,ProbOracleComp.runWith_sample,P,v,eq,PMF.map_comp,Function.comp_def,sim _ _ _ _ _ _ ok] using hh

end Foundations.SigChallengeIDVerifierOpenPort
