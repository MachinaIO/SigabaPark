import Definitions.Def_Foundations_GuardedSilentPort
import Definitions.Def_Foundations_GuardedPrefixEncodedGame

/-! A stopped prefix guard preserves an arbitrary host state and emits no further host requests. -/
namespace Foundations.GuardedSilentGame
open SigabaNeo Cslib EncodedPRF
open GuardedPrefixHost (State enc next room packet)
open GuardedPrefixHistory (bit history)
open GuardedStateRelay (W)
noncomputable def port (B N C S : ℕ) (E : Machine) :=
  GuardedSilentPort.port (packet B N C S E []) S (room C+1) C
theorem step {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (B N C S : ℕ) (E : Machine)
    (q x : W) (s : State) (he : E.run q=PMF.pure x) (hq : q.length≤C) (hs : q.length≤S)
    (hx : x.length≤C) (hl : (history (s.getD [])).length≤C)
    (hn : (s.getD []).length≤N) (width : ∀ z ∈ s.getD [],z.1.length<B ∧ z.2.length<B)
    (out : ∀ dest u,∀ z ∈ (O (0,dest) u).support,z.1.length≤S) :
    Relay.FwdRuns O (port B N C S E) (Inline.layout q [] (enc s)) (fun u =>
      if s.isNone || bit q x (s.getD []) then PMF.pure (Inline.layout q [] [],u)
      else (O (0,x) u).map fun z => (Inline.layout q z.1 (enc (some ((q,x)::s.getD []))),z.2)) := by
  have h := GuardedSilentPort.call (packet B N C S E []) S (room C+1) C O q (enc s)
    (next [] q x s).1 (enc (next [] q x s).2) hs (by cases s <;> simp_all [enc,GuardedPacketFrames.log,room] <;> omega)
    (by unfold next;split <;> simp_all)
    (by unfold next;split
        · simp [enc,GuardedPacketFrames.log]
        · simp [enc,GuardedPacketFrames.log,history,GuardedPrefixHistory.words,SigabaNeo.Tape.Prog.encodeTuple_cons,room] at *;omega)
    (GuardedPrefixHost.prepared B N C S E [] q x s he hq hx (by simp) hl hn width) (out _)
  by_cases bad : (s.isNone || bit q x (s.getD []))=true <;>
    simpa only [port,next,bad,ite_true,ite_false,enc,Option.isNone_none,Option.isNone_some,GuardedPacketFrames.log,
      Bool.false_eq_true,List.cons_ne_nil] using h

def exit (b : Bool) (w : Bool) (s : State) := if s.isNone then b else w
noncomputable def play {B : ℕ} (g : W → W) (e : Relay.WordLe B → W) (b : Bool) :
    Tree (Relay.WordLe B) W → State → Bool × List W
  | .pure v,s => (exit b v s,[])
  | .liftBind q k,s =>
    if s.isNone || bit q.val (e q) (s.getD []) then play g e b (k []) none
    else let v := play g e b (k (g (e q))) (some ((q.val,e q)::s.getD []))
         (v.1,e q::v.2)

theorem stopped {B : ℕ} (g : W → W) (e : Relay.WordLe B → W) (b : Bool) (a : Tree (Relay.WordLe B) W) :
    play g e b a none=(b,[]) := by
  induction a with
  | pure v => rfl
  | liftBind q k ih => exact ih []

theorem trace {B : ℕ} (g : W → W) (e : Relay.WordLe B → W) (b : Bool) (a : Tree (Relay.WordLe B) W)
    (s : List (Relay.WordLe B)) :
    play g e b a (some (GuardedPrefixSession.pairs e s)) =
      transcript g (RandomPrefixGuard.guardQuery MaskedLastPrefix.related e b s a) := by
  classical
  induction a generalizing s with
  | pure v => rfl
  | liftBind q k ih =>
    have eq : GuardedPrefixHistory.bad q.val (e q) (GuardedPrefixSession.pairs e s) ↔
        ∃ z∈s,q≠z ∧ MaskedLastPrefix.related (e q) (e z) := by
      simp [GuardedPrefixHistory.bad,GuardedPrefixSession.pairs,Subtype.ext_iff]
    rw [play,RandomPrefixGuard.guardQuery]
    by_cases h : ∃ z∈s,q≠z ∧ MaskedLastPrefix.related (e q) (e z)
    · simp [bit,h,eq,stopped,transcript]; rfl
    · simp only [Option.isNone_some,Option.getD_some,Bool.false_or,bit,decide_eq_false (mt eq.mp h),Bool.false_eq_true,
        ite_false,h,transcript]
      exact congrArg (fun v : Bool × List W => (v.1,e q::v.2)) (ih (g (e q)) (q::s))
end Foundations.GuardedSilentGame
