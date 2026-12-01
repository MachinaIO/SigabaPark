import Definitions.Def_Foundations_GuardedPacketFrames

/-! Combined keyed history scan, host query and persistent stop flag in a native oracle routine. -/
namespace Foundations.GuardedPrefixHost
open SigabaNeo Cslib Turing
open GuardedStateRelay (W)
open GuardedPrefixHistory (history bit)
open GuardedPacketFrames (log)
abbrev State := Option (List (W × W))
def enc (s : State) := log s.isNone (history (s.getD []))
def room (C : ℕ) := 6*C+10
noncomputable def packet (B N C S : ℕ) (E : Machine) (dummy : W) :=
  (GuardedPacketFrames.pre C).andThenLin ((GuardedPrefixEncoder.machine B N C E).andThenLin
    ((GuardedPacketFrames.normal (24*C+32) dummy).andThenLin (GuardedPacketFrames.post S (room C))))
noncomputable def next (dummy q x : W) (s : State) : W × State :=
  if s.isNone || bit q x (s.getD []) then (dummy,none) else (x,some ((q,x)::s.getD []))

theorem prepared (B N C S : ℕ) (E : Machine) (dummy q x : W) (s : State)
    (he : E.run q=PMF.pure x) (hq : q.length≤C) (hx : x.length≤C) (hd : dummy.length≤C)
    (hl : (history (s.getD [])).length≤C) (hn : (s.getD []).length≤N)
    (width : ∀ z ∈ s.getD [],z.1.length<B ∧ z.2.length<B) :
    (packet B N C S E dummy).run (encodeTuple [q,enc s])=
      PMF.pure (encodeTuple [NMAC.ComparePhase.request (next dummy q x s).1 S,enc (next dummy q x s).2]) := by
  let xs := s.getD []
  have l : (history ((q,x)::xs)).length≤room C := by
    have eq : history ((q,x)::xs)=MultiTapeTM.frame q++(MultiTapeTM.frame x++history xs) := by simp [history,GuardedPrefixHistory.words,SigabaNeo.Tape.Prog.encodeTuple_cons]
    rw [eq]
    simp only [List.length_append,MultiTapeTM.length_frame,room];dsimp only [xs] at *;omega
  have nonempty : history ((q,x)::xs)≠[] := by
    simp [history,GuardedPrefixHistory.words,SigabaNeo.Tape.Prog.encodeTuple_cons,MultiTapeTM.frame]
  have actual : (if s.isNone then [] else history xs)=history xs := by cases s <;> rfl
  rw [packet,Machine.run_andThenLin,enc,GuardedPacketFrames.prep C s.isNone q (history xs) hq hl,
    PMF.pure_bind,actual,Machine.run_andThenLin,GuardedPrefixEncoder.law B N C E s.isNone q x xs he hq hx hl hn width,
    PMF.pure_bind,Machine.run_andThenLin]
  unfold next
  by_cases stop : (s.isNone || bit q x xs)=true
  · simp only [xs] at stop
    simp [xs,stop,GuardedPacketFrames.norm _ dummy [] (by simp),GuardedPacketFrames.output S (room C) dummy []
      (by unfold room;omega) (by simp),enc,log]
  · have clean : (s.isNone || bit q x xs)=false := Bool.eq_false_iff.mpr stop
    let h := history ((q,x)::xs)
    have bound : (encodeTuple [x,h]).length≤24*C+32 := by rw [PRFMAC.length_two];change 2*x.length+2*(history ((q,x)::xs)).length+2≤_;unfold room at l;omega
    have ne : encodeTuple [x,h]≠[] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons,MultiTapeTM.frame]
    simp only [show s.getD []=xs from rfl,clean,Bool.false_eq_true,ite_false]
    rw [GuardedPacketFrames.norm _ dummy _ bound,if_neg ne,PMF.pure_bind,
      GuardedPacketFrames.output S (room C) x h (by unfold room;omega) l,if_neg nonempty]
    rfl

theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (B N C S : ℕ) (E : Machine)
    (dummy q x : W) (s : State) (he : E.run q=PMF.pure x) (hq : q.length≤C) (hs : q.length≤S)
    (hx : x.length≤C) (hd : dummy.length≤C) (hl : (history (s.getD [])).length≤C)
    (hn : (s.getD []).length≤N) (width : ∀ z ∈ s.getD [],z.1.length<B ∧ z.2.length<B)
    (out : ∀ u,∀ z ∈ (O (0,(next dummy q x s).1) u).support,z.1.length≤S) :
    Relay.FwdRuns O (GuardedStateRelay.port (packet B N C S E dummy) S (room C+1) C) (Inline.layout q [] (enc s))
      (fun u => (O (0,(next dummy q x s).1) u).map fun z => (Inline.layout q z.1 (enc (next dummy q x s).2),z.2)) := by
  apply GuardedStateRelay.call _ _ _ _ O q _ _ _ hs _ _ _ (prepared B N C S E dummy q x s he hq hx hd hl hn width) out
  · cases s <;> simp_all [enc,log,room] <;> omega
  · unfold next;split <;> assumption
  · unfold next;split
    · simp [enc,log]
    · simp [enc,log,history,GuardedPrefixHistory.words,SigabaNeo.Tape.Prog.encodeTuple_cons,room] at *;omega
end Foundations.GuardedPrefixHost
