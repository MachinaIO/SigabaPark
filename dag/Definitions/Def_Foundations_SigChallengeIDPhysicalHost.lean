import Definitions.Def_Foundations_SigChallengeIDBank

/-! # Realization of all eight operations by the initialized native host family -/
namespace Foundations.SigChallengeIDPhysicalHost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDFirstWitnessTape (savedWord)
open SigChallengeIDVerifierOpenPort (packet spent)
open SigChallengeIDVerifierJournal (journal)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDHostInvariant (setup input finish)
open SigChallengeIDBank (six twelve layout)
open SigChallengeIDHostFamily (extend localPort)

noncomputable def family (weak : Bool) (pw : W) (n L B : ℕ) (i : Fin 8) :=
  if i=7 then localPort ((SigChallengeIDBootstrap.setup weak B).map SigChallengeIDPacketRetirement.lo) B
  else SigChallengeIDHostFamily.family weak pw [] n L B i

theorem prover_open {U : Type} (O : Fin 2 × W → StateT U PMF W) (B : ℕ) (q : W)
    (s : State) (hq : q.length≤B) (hs : (enc s).length≤B) :
    let r := SigChallengeIDProverOpenPort.reply s.game
    Relay.FwdRuns O (localPort (extend (SigChallengeIDProverOpenPort.program B)) B) (Inline.layout q [] (enc s))
      (fun u => PMF.pure (Inline.layout q r.1 (enc (putGame s r.2)),u)) := by
  intro r
  let j := spent s.game::journal s.game.verifiers
  have sz := hs
  change (SigChallengeIDProverOpenPort.packet s.vk (savedWord s.saved) j s.game).length≤B at sz
  simp [SigChallengeIDProverOpenPort.packet,SigChallengeIDControlPorts.pack,SigChallengeIDSlotOpening.bits] at sz
  have law := SigChallengeIDProverOpenPort.law B q s.vk (savedWord s.saved) j s.game (by omega) (by omega) (by omega) (by omega)
  have eq : SigChallengeIDProverOpenPort.packet s.vk (savedWord s.saved) j r.2=enc (putGame s r.2) := by
    cases e : s.game.impersonating <;> simp [r,SigChallengeIDProverOpenPort.reply,e,j,enc,putGame,packet,
      SigChallengeIDJournalFrame.word,SigChallengeIDProverOpenPort.packet,spent]
  exact six O _ (SigChallengeIDProverOpenPort.shape B).1 (SigChallengeIDProverOpenPort.shape B).2 _ _ _ _ _ hq hs (eq ▸ law)

theorem response {U : Type} (O : Fin 2 × W → StateT U PMF W) (n L B : ℕ) (q : W) (s : State)
    (hq : q.length≤B) (hs : (enc s).length≤B) (good : SigChallengeIDVerifierRetire.good n s.game.verifiers) :
    Relay.FwdRuns O (SigChallengeIDResponsePort.port 0 n L B) (Inline.layout q [] (enc s)) (fun u =>
      (prover O n L q s u).map fun r => (Inline.layout q r.1 (enc r.2.1),r.2.2)) := by
  have law := SigChallengeIDResponsePort.runs O 0 s.game.impersonating (spent s.game) n L B q s.vk (savedWord s.saved)
    s.game.verifiers s.game.provers hq hs good
  dsimp only at law
  let out := SigChallengeIDPacketDispatch.result false s.game.impersonating q s.game.verifiers s.game.provers
  have rows : out.rows=s.game.verifiers := by unfold out SigChallengeIDPacketDispatch.result;split <;> simp <;> split <;> rfl
  dsimp only [out] at rows
  convert law using 1 <;> try rfl
  funext u
  dsimp only [prover]
  split <;> simp only [PMF.map_comp,PMF.pure_map,Function.comp_def,enc,putGame,packet,rows,spent] <;> rfl

theorem complete {U : Type} (O : Fin 2 × W → StateT U PMF W) (n B : ℕ) (q : W) (s : State)
    (hq : q.length≤B) (hs : (enc s).length≤B) (good : SigChallengeIDVerifierRetire.good n s.game.verifiers) :
    Relay.FwdRuns O (SigChallengeIDFinishCost.port 1 n B) (Inline.layout q [] (enc s)) (fun u =>
      (verifier O q s u).map fun r => (Inline.layout q r.1 (enc r.2.1),r.2.2)) := by
  cases e : SigChallengeIDFinishPrimitive.entry q s.game with
  | none =>
    simp only [verifier,e,PMF.pure_map,enc];exact SigChallengeIDFinishPort.rejected O 1 n B q s.vk s.saved s.game hq hs good e
  | some v =>
    obtain ⟨i,c,a,z⟩ := v
    simp only [verifier,e,PMF.map_comp,Function.comp_def,close,enc,packet,spent];exact
      SigChallengeIDFinishPort.live O 1 n B q s.vk s.saved s.game i c z a hq hs good e

set_option maxHeartbeats 2000000 in
theorem physical {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L T j : ℕ)
    (i : Fin 8) (q : W) (s : State) (hq : q.length≤T) (hs : Inv T n (j+1) s) :
    let B := packetCap T n
    Relay.FwdRuns O (family weak pw n L B i) (Inline.layout q [] (enc s)) (fun u =>
      ((SigChallengeIDHostDriver.ports (setup weak) (input pw) (session O weak n L) finish) (i,q) (s,u)).map
        fun r => (Inline.layout q r.1 (enc r.2.1),r.2.2)) := by
  intro B
  have hq' : q.length≤B := hq.trans (by dsimp [B,packetCap];omega)
  have hw := storage hs
  have good : SigChallengeIDVerifierRetire.good n s.game.verifiers := fun c b mem => (hs.1.1 c b mem).1
  have lens := SigChallengeIDFinishPort.bounds n B q s.vk s.saved s.game hw
  let rest := MultiTapeTM.frame (spent s.game::journal s.game.verifiers)++bits s.game.provers
  fin_cases i
  · change Relay.FwdRuns O _ _ (fun u => (PMF.pure ((SigChallengeIDProverOpenPort.reply s.game).1,putGame s (SigChallengeIDProverOpenPort.reply s.game).2,u)).map _)
    simp only [PMF.pure_map];exact prover_open O B q s hq' hw
  · exact response O n L B q s hq' hw good
  · have law := six O SigChallengeIDControlPorts.beginP ⟨trivial,trivial⟩ rfl B q (enc s) []
        (enc (putGame s {s.game with impersonating:=true})) hq' hw
        (SigChallengeIDControlPorts.begin_law q s.vk (savedWord s.saved) rest s.game.impersonating)
    change Relay.FwdRuns O _ _ (fun u => (PMF.pure (([] : W),putGame s {s.game with impersonating:=true},u)).map _)
    simp only [PMF.pure_map];exact law
  · let P := SigChallengeIDVerifierOpenPort.program weak n (SigChallengeIDSharedOpenPorts.bound n B)
    have h := twelve O P (SigChallengeIDVerifierOpenPort.shape ..) B q (enc s) hq' hw
    obtain ⟨a,b,c,d,e⟩ := SigChallengeIDSharedOpenPorts.inputs n B s.vk (savedWord s.saved) s.game hw
    have ll := SigChallengeIDVerifierOpenPort.law weak n _ q s.vk (savedWord s.saved) s.game a b c d e
    change P.law _=_ at ll
    rw [show enc s=packet s.vk (savedWord s.saved) s.game from rfl,ll] at h
    change Relay.FwdRuns O _ _ (fun u => (((SigChallengeIDVerifierOpenPort.reply weak n s.game).map _).map _))
    simp only [PMF.map_comp,Function.comp_def,layout] at h ⊢;exact h
  · exact complete O n B q s hq' hw good
  · have law := six O _ (SigChallengeIDControlPorts.shapes false pw B).1 (SigChallengeIDControlPorts.shapes false pw B).2
        B q (enc s) _ _ hq' hw (SigChallengeIDControlPorts.select_law false pw B q s.vk (savedWord s.saved) rest s.game.impersonating lens.1 lens.2.1)
    change Relay.FwdRuns O _ _ (fun u => (PMF.pure ((encodeTuple [pw,s.vk]),s,u)).map _)
    simp only [PMF.pure_map];exact law
  · have law := six O _ (SigChallengeIDControlPorts.shapes true pw B).1 (SigChallengeIDControlPorts.shapes true pw B).2
        B q (enc s) _ _ hq' hw (SigChallengeIDControlPorts.select_law true pw B q s.vk (savedWord s.saved) rest s.game.impersonating lens.1 lens.2.1)
    change Relay.FwdRuns O _ _ (fun u => (PMF.pure ((savedWord s.saved),s,u)).map _)
    simp only [PMF.pure_map];exact law
  · let P := SigChallengeIDBootstrap.setup weak B
    have h := twelve O P (SigChallengeIDBootstrap.resources ..).1 B q (enc s) hq' hw
    have run := SigChallengeIDBootstrap.law weak B q (enc s) hq'
    rw [law_eq_run_of_coinFree _ (SigChallengeIDBootstrap.resources weak B).2.1,run] at h
    change Relay.FwdRuns O _ _ (fun u => ((PMF.pure (initial (SigChallengeIDBootstrap.key weak q),u)).map _).map _)
    simp only [PMF.pure_map,layout] at h ⊢;exact h

end Foundations.SigChallengeIDPhysicalHost
