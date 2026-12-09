import Definitions.Def_Foundations_SigChallengeIDBootstrap
import Definitions.Def_Foundations_SigChallengeIDCappedSessions

/-! # The eight-port host state and its remaining-clock invariant -/
namespace Foundations.SigChallengeIDHostState
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDFinishPrimitive (Saved entry)
open SigChallengeIDFirstWitnessTape (savedWord retain)
open SigChallengeIDVerifierOpenPort (packet)
open SigChallengeIDSessionClock (slots)
open SigChallengeIDSessionInvariant (valid)
open SigChallengeIDPacketDispatch (result)

structure State where
  vk : W
  saved : Saved
  game : ID.GameState

def initial (vk : W) : State := ⟨vk,none,{}⟩
def enc (s : State) := packet s.vk (savedWord s.saved) s.game
def witnessCap (T n : ℕ) := 2*(n+T)+2
def outputCap (pw : W) (T n L : ℕ) := 2*(pw.length+2*T+n+L)+8
def packetCap (T n : ℕ) := 2*(T+witnessCap T n)+2*T*(2*n+5)+8
def Inv (T n j : ℕ) (s : State) :=
  valid n s.game ∧ slots s.game+j≤T ∧ s.vk.length≤T ∧ (savedWord s.saved).length≤witnessCap T n

theorem init_inv (T n j : ℕ) (vk : W) (hj : j≤T) (hv : vk.length≤T) : Inv T n j (initial vk) :=
  ⟨SigChallengeIDSessionInvariant.initial n,by simpa [initial,slots] using hj,hv,Nat.zero_le _⟩
theorem mono {T n j : ℕ} {s : State} (h : Inv T n (j+1) s) : Inv T n j s :=
  ⟨h.1,by have := h.2.1;omega,h.2.2⟩
theorem storage {T n j : ℕ} {s : State} (h : Inv T n j s) : (enc s).length≤packetCap T n := by
  have hslots : slots s.game≤T := by have := h.2.1;omega
  exact (SigChallengeIDCappedSessions.packet_size n T _ _ _ ⟨h.1,hslots⟩).trans
    (by dsimp [packetCap];have := h.2.2;omega)

def putGame (s : State) (g : ID.GameState) := {s with game:=g}
noncomputable def prover {U : Type} (O : Fin 2 × W → StateT U PMF W) (n L : ℕ) (q : W)
    (s : State) (u : U) : PMF (W × State × U) :=
  let r := result false s.game.impersonating q s.game.verifiers s.game.provers
  let s' := putGame s {s.game with provers:=r.provers}
  if hd r.token && decide (r.payload.length=n) then (O (0,r.payload) u).map fun t => (t.1.take L,s',t.2)
  else PMF.pure ([],s',u)

def close (s : State) (i : ℕ) (c : W) (a : Bool) (z : W) (ok : Bool) : State :=
  ⟨s.vk,retain s.saved a ok c z,{s.game with verifiers:=s.game.verifiers.set i none,won:=s.game.won || (a && ok)}⟩
noncomputable def verifier {U : Type} (O : Fin 2 × W → StateT U PMF W) (q : W) (s : State) (u : U) :
    PMF (W × State × U) :=
  match entry q s.game with
  | none => PMF.pure ([],s,u)
  | some (i,c,a,z) => (O (1,encodeTuple [c,z]) u).map fun t =>
      let ok := t.1==encBit true
      (encBit ok,close s i c a z ok,t.2)

noncomputable def session {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (n L : ℕ)
    (arg : Fin 5 × W) : StateT (State × U) PMF W := fun (s,u) =>
  let o := arg.1
  if o=0 then let r := SigChallengeIDProverOpenPort.reply s.game; PMF.pure (r.1,putGame s r.2,u)
  else if o=1 then prover O n L arg.2 s u
  else if o=2 then PMF.pure ([],putGame s {s.game with impersonating:=true},u)
  else if o=3 then (SigChallengeIDVerifierOpenPort.reply weak n s.game).map fun r => (r.1,putGame s r.2,u)
  else verifier O arg.2 s u

theorem entry_width {n : ℕ} {q : W} {s : State} {i : ℕ} {c z : W} {a : Bool}
    (hs : valid n s.game) (h : entry q s.game=some (i,c,a,z)) : c.length=n ∧ z.length≤q.length := by
  refine ⟨(hs.1 _ _ (SigChallengeIDFinishPrimitive.member _ _ _ h)).1,?_⟩
  unfold entry at h
  cases e : decodeArgs 2 q with
  | none => simp [e] at h
  | some xs =>
    obtain ⟨ind,w,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some e).1
    rw [←(EtM.decodeArgs_some e).2,PRFMAC.length_two]
    simp [e,bind,Option.bind] at h
    split at h <;> simp_all
    split at h <;> simp_all <;> omega

theorem close_inv {T n j : ℕ} {q : W} {s : State} {i : ℕ} {c z : W} {a : Bool}
    (hs : Inv T n (j+1) s) (hq : q.length≤T) (h : entry q s.game=some (i,c,a,z)) (ok : Bool) :
    Inv T n j (close s i c a z ok) := by
  have width := entry_width hs.1 h
  refine ⟨SigChallengeIDSessionInvariant.retire _ _ _ _ hs.1,?_,hs.2.2.1,?_⟩
  · have := hs.2.1;simp [slots,close] at *;omega
  · change (savedWord (retain ..)).length≤_
    unfold retain;split
    · simp [savedWord,witnessCap,PRFMAC.length_two];omega
    · exact hs.2.2.2

end Foundations.SigChallengeIDHostState
