import Definitions.Def_Foundations_MACChallengeIDLocalJournalCost
import Definitions.Def_Foundations_SigChallengeIDSigningRelay

/-! # Bounding the signing journal along an adaptive execution -/
namespace Foundations.MACChallengeIDReachableStorage
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference)
open SigChallengeIDSessionClock (growth)
open MACChallengeIDSessionJournal (atk)
open VerificationDenyTape (history)

theorem count_step (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W) (q : Fin 6 × W) (s : Core) :
    ∀ y∈(reference atk n sig dec q s).support,y.2.2.2.length≤s.2.2.length+1 := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  dsimp only
  split <;> simp

def widths (n Z : ℕ) (s : Core) := ∀ x∈s.2.2,x.1.length≤n ∧ x.2.length≤Z

theorem width_step (n Z : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (bound : ∀ c,∀ z∈(sig c).support,z.length≤Z) (q : Fin 6 × W) (s : Core) (old : widths n Z s) :
    ∀ y∈(reference atk n sig dec q s).support,widths n Z y.2 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  intro a ha
  change a∈(if SigChallengeIDSigningHistory.signing atk n q.1 q.2 s.1 then _ else _) at ha
  split at ha
  · rename_i on
    rcases List.mem_append.mp ha with h|h
    · exact old _ h
    obtain rfl := List.mem_singleton.mp h
    rcases q with ⟨i,w⟩
    have hi : i=2 := by unfold SigChallengeIDSigningHistory.signing at on;split at on <;> simp_all
    subst i
    have el := SigChallengeIDResponseJournal.eligibility atk n w s.1
    rw [if_pos on] at el
    rw [SigChallengeIDRespondPrimitive.local_law] at hx
    unfold SigChallengeIDRespondPrimitive.eligible at el
    split at el
    · rename_i enabled
      rw [if_pos enabled] at hx
      cases e : SigChallengeIDRespondPrimitive.slot w s.1 with
      | none => simp [e] at el
      | some v =>
        obtain ⟨j,c⟩ := v
        by_cases hc : c.length=n
        · simp [e,hc] at el
          simp only [e,hc,ite_true] at hx
          obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
          exact ⟨by simpa [←el] using hc.le,bound c z hz⟩
        · simp [e,hc] at el
    · contradiction
  · exact old _ ha

theorem reachable (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    let O := fun r : Fin atk.channels.length × W => reference atk n (MAC.sign q J k) dec (atk.channels.get r.1,r.2)
    ∀ y∈(A.runWith O input (({} : ID.GameState),none,[])).support,
      (history y.2.2.2.reverse).length≤A.time*(4*(n+(J.machine MAC.Alg.sign).time)+5) := by
  intro O y hy
  let start : Core := ({},none,[])
  let Z := (J.machine MAC.Alg.sign).time
  have raw := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  have cost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time input) A.time := raw.of_le (fun r => by rcases r with _|_ <;> simp)
  have len := growth O (fun s : Core => s.2.2.length) (fun r s => count_step n _ dec _ s) cost start y hy
  change  y.2.2.2.length≤0+A.time at len
  have inv := Split.support_runWith_inv O (widths n Z)
    (fun r s hs => width_step n Z _ dec (fun c z hz => SigChallengeIDSigningRelay.mac_len q J k c z hz) _ s hs)
    (A.machine.runOracle A.time input) start (by intro x hx;contradiction)
  have hy' := inv y hy
  have sz := MACChallengeIDLocalJournalCost.history_size y.2.2.2.reverse n Z (fun x hx => hy' x (by simpa using hx))
  simpa using sz.trans (Nat.mul_le_mul_right _ (show y.2.2.2.reverse.length≤A.time by simpa using len))

end Foundations.MACChallengeIDReachableStorage
