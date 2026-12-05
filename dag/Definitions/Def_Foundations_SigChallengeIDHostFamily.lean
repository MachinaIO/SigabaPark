import Definitions.Def_Foundations_SigChallengeIDFinishPort

/-! # Eight-port host for signing and verifier evaluation
The five adversary-facing operations occupy ports zero through four. The
driver uses the remaining three for the identification input, candidate
output and initialization. The verification channel accepts framed pairs.
-/
namespace Foundations.SigChallengeIDHostFamily
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDControlPorts (W pack)
open SigChallengeIDVerifierOpenPort (packet)
open SigChallengeIDPacketRetirement (lo)
open SigChallengeIDJournalAllocate (emb)
open MultiTapeTM (frame)

def extend (P : Prog 6) := (P.map emb).map lo
def rest := frame (false::SigChallengeIDVerifierJournal.journal [])
def setup (weak : Bool) (params : W) (B : ℕ) : Prog 6 :=
  if weak then NumberKit.emitW 2 (packet [] [] {}) else
    SigChallengeIDControlPorts.setupP (frame params).length B ⨾ NumberKit.emitW 2 rest

theorem init (weak : Bool) (params vk : W) (B : ℕ) (h : (frame vk).length≤B) :
    let q := if weak then params else encodeTuple [params,vk]
    (setup weak params B).run (SigChallengeIDControlPorts.tapes q [] [])=
      SigChallengeIDControlPorts.tapes q [] (packet (if weak then [] else vk) [] {}) := by
  intro q
  cases weak
  · simp only [q,Bool.false_eq_true,ite_false]
    rw [setup,if_neg (by decide),run_seq,SigChallengeIDControlPorts.setup_law params vk B h,NumberKit.run_emitW]
    funext j;fin_cases j <;> simp [SigChallengeIDControlPorts.tapes,Inline.layout,packet,SigChallengeIDJournalFrame.word,pack,rest,
      SigChallengeIDVerifierOpenPort.spent,SigChallengeIDSlotOpening.bits,List.append_assoc]
  · rw [setup,if_pos rfl,NumberKit.run_emitW];funext j;fin_cases j <;> rfl

noncomputable def localPort (P : Prog 24) (B : ℕ) : Relay.FwdRoutine 24 2 :=
  fwdF (SigChallengeIDOptionalQuery.localM 2 P) (RejectionForward.work P.pcount B)

noncomputable def family (weak : Bool) (idParams authParams : W) (n L B : ℕ) : Fin 8 → Relay.FwdRoutine 24 2 :=
  ![localPort (extend (SigChallengeIDProverOpenPort.program B)) B,
    SigChallengeIDResponsePort.port 0 n L B,
    localPort (extend SigChallengeIDControlPorts.beginP) B,
    localPort ((SigChallengeIDVerifierOpenPort.program weak n (SigChallengeIDSharedOpenPorts.bound n B)).map lo) B,
    SigChallengeIDFinishCost.port 1 n B,
    localPort (extend (SigChallengeIDControlPorts.selectP false idParams B)) B,
    localPort (extend (SigChallengeIDControlPorts.selectP true idParams B)) B,
    localPort (extend (setup weak authParams B)) B]

noncomputable def machine (weak : Bool) (idParams authParams : W) (n L B R V N U : ℕ) (A : Machine 5) :=
  SigChallengeIDNativeHost.host A R V N (family weak idParams authParams n L B) [] U

theorem local_bounds (P : Prog 24) (B C : ℕ) (h : P.LoopFree) (sz : P.pcount≤C) :
    (localPort P B).time≤RejectionForward.work C B ∧ Fintype.card (localPort P B).State≤60*C := by
  refine ⟨Nat.mul_le_mul sz (by omega),?_⟩
  rw [localPort,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree h).trans (Nat.mul_le_mul_left _ sz)

theorem mapped {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) :
    ((P.map f).LoopFree ↔ P.LoopFree) ∧ (P.map f).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,LoopFree,pcount]

def localCount (pw aw : W) (n B : ℕ) :=
  120*(n+SigChallengeIDSharedOpenPorts.bound n B+3)+40*(B+2)+2*pw.length+2*aw.length+30

theorem local_components (weak : Bool) (pw aw : W) (n B : ℕ) :
    let C := localCount pw aw n B
    ∀ P∈[extend (SigChallengeIDProverOpenPort.program B),extend SigChallengeIDControlPorts.beginP,
      (SigChallengeIDVerifierOpenPort.program weak n (SigChallengeIDSharedOpenPorts.bound n B)).map lo,
      extend (SigChallengeIDControlPorts.selectP false pw B),extend (SigChallengeIDControlPorts.selectP true pw B),
      extend (setup weak aw B)], P.LoopFree ∧ P.pcount≤C := by
  intro C P hp
  have lf {k j : ℕ} (e : Fin k → Fin j) (p : Prog k) := (mapped e p).1
  have sz {k j : ℕ} (e : Fin k → Fin j) (p : Prog k) := (mapped e p).2
  have prov := SigChallengeIDProverOpenPort.size B
  have ver := SigChallengeIDVerifierOpenPort.size weak n (SigChallengeIDSharedOpenPorts.bound n B)
  have set := SigChallengeIDControlPorts.setup_count (frame aw).length B
  have restLen : rest.length=5 := rfl
  have blankLen : (packet [] [] {}).length=8 := rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [extend,lf,sz]
  all_goals first
    | exact ⟨(SigChallengeIDProverOpenPort.shape B).1,prov.trans (by dsimp [C,localCount];omega)⟩
    | exact ⟨SigChallengeIDVerifierOpenPort.shape ..,ver.trans (by dsimp [C,localCount];omega)⟩
    | solve | simp [SigChallengeIDControlPorts.beginP,LoopFree,pcount,C,localCount]
    | apply And.intro (SigChallengeIDControlPorts.shapes ..).1
      simp [SigChallengeIDControlPorts.selectP,pcount,pcount_rdN,pcount_frmN,DHM.pcount_emitW,C,localCount];omega
    | cases weak <;> simp [setup,LoopFree,pcount,(SigChallengeIDControlPorts.setup_shape ..).1,DHM.lf_emitW,DHM.pcount_emitW,restLen,blankLen,C,localCount] at * <;> omega

end Foundations.SigChallengeIDHostFamily
