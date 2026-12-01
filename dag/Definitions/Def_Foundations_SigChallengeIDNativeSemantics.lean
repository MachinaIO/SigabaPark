import Definitions.Def_Foundations_SigChallengeIDHostExecution

/-! # Relating the physical host transitions to the primitive challenge-response calls -/
namespace Foundations.SigChallengeIDNativeSemantics
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDRespondPrimitive (slot retired response)
open SigChallengeIDVerifierOpenPort (active)
open SigChallengeIDFirstWitnessTape (retain)
open SigChallengeIDFinishPrimitive (entry done)

theorem prover_law {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (n L : ℕ) (q : W)
    (s : State) (u : U) :
    prover O n L q s u=(ProbOracleComp.runWith O (response 0 (active weak) n q s.game) u).map
      fun r => (r.1.1.take L,putGame s r.1.2,r.2) := by
  have probe : (active weak).probeProver=true := by cases weak <;> rfl
  unfold prover response slot SigChallengeIDPacketDispatch.result
  simp only [probe,Bool.true_and]
  cases e : decodeArgs 2 q with
  | none => cases h : s.game.impersonating <;> simp [h,e,hd,ProbOracleComp.runWith_pure,putGame] <;> rw [←h]
  | some xs =>
    obtain ⟨i,w,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some e).1
    cases phase : s.game.impersonating
    · cases ei : ID.decodeIndex i with
      | none => simp [phase,e,ei,SigChallengeIDSlotInvariant.transition,hd,ProbOracleComp.runWith_pure,putGame,bind,Option.bind] <;> rw [←phase]
      | some j =>
        cases live : s.game.provers.getD j none with
        | none =>
          simp at live
          simp [phase,e,ei,live,SigChallengeIDSlotInvariant.transition,hd,ProbOracleComp.runWith_pure,putGame,bind,Option.bind] <;> rw [←phase]
        | some z =>
          simp at live
          by_cases len : w.length=n <;> simp [phase,e,ei,live,len,SigChallengeIDSlotInvariant.transition,
            hd,ProbOracleComp.runWith_query,ProbOracleComp.runWith_map,ProbOracleComp.runWith_pure,putGame,
            retired,bind,Option.bind,PMF.map_comp,Function.comp_def]
    · simp [phase,e,hd,ProbOracleComp.runWith_pure,putGame] <;> rw [←phase]

def marked (s : State) := s.game.won=s.saved.isSome

theorem decision (s : State) (h : marked s) (i : ℕ) (c : W) (a : Bool) (z : W) (ok : Bool) :
    let r := done s.game s.saved (i,c,a,z) ok
    (r.1,({vk:=s.vk,saved:=r.2.2,game:=r.2.1} : State))=(encBit ok,close s i c a z ok) := by
  unfold marked at h
  dsimp only [done,close]
  rw [h]
  cases s.saved <;> cases a <;> cases ok <;> rfl

theorem closed_marked (s : State) (h : marked s) (i : ℕ) (c : W) (a : Bool) (z : W) (ok : Bool) :
    marked (close s i c a z ok) := by
  unfold marked close at *
  simp only [h]
  cases s.saved <;> cases a <;> cases ok <;> rfl

theorem step_marked {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (n L : ℕ)
    (i : Fin 5) (q : W) (s : State) (u : U) (h : marked s) :
    ∀ r∈(session O weak n L (i,q) (s,u)).support,marked r.2.1 := by
  intro r hr
  fin_cases i
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    change (SigChallengeIDProverOpenPort.reply s.game).2.won=s.saved.isSome
    unfold SigChallengeIDProverOpenPort.reply;split <;> exact h
  · change r∈(prover O n L q s u).support at hr
    dsimp only [prover] at hr
    split at hr
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr;exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact h
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact h
  · obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    unfold SigChallengeIDVerifierOpenPort.reply at hx
    split at hx
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx;exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hx;exact h
  · change r∈(verifier O q s u).support at hr
    unfold verifier at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact h
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr;exact closed_marked s h _ _ _ _ _

theorem valid_step {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (n L : ℕ)
    (i : Fin 5) (q : W) (s : State) (u : U) (hs : SigChallengeIDSessionInvariant.valid n s.game) :
    ∀ r∈(session O weak n L (i,q) (s,u)).support,SigChallengeIDSessionInvariant.valid n r.2.1.game := by
  let T := SigChallengeIDSessionClock.slots s.game+q.length+s.vk.length+(SigChallengeIDFirstWitnessTape.savedWord s.saved).length+2
  have h : Inv T n 1 s := ⟨hs,by dsimp [T];omega,by dsimp [T];omega,by dsimp [T,witnessCap];omega⟩
  intro r hr
  exact (SigChallengeIDHostInvariant.session_step O weak [] n L T 0 i q s u (by dsimp [T];omega) h r hr).1.1

end Foundations.SigChallengeIDNativeSemantics
