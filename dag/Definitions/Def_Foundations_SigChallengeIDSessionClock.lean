import Definitions.Def_Foundations_SigChallengeIDVerifierOpenPort
import Definitions.Def_Foundations_PKE_OneCCAtoCCA

/-! # Physical storage bound from the adversary clock

The sum of the two allocated session counts increases by at most one per
operation. Accordingly, the full verifier/prover packet in any actual active
run has a uniform size bound even with interleaving and repeated closes.
-/
namespace Foundations.SigChallengeIDSessionClock
open SigabaNeo Cslib SigChallengeIDSession
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierOpenPort (packet)
def slots (s : ID.GameState) := s.provers.length+s.verifiers.length

theorem step (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (q : Fin 6 × W) (s : ID.GameState) :
    ∀ x ∈ (handler atk n sign dec q s).support,slots x.2≤slots s+1 := by
  unfold handler prove finish
  repeat' split
  all_goals intro x hx
  all_goals first
    | obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals simp [slots] <;> omega

theorem growth {Q R S A : Type} (O : Q → StateT S PMF R) (m : S → ℕ)
    (inc : ∀ q s,∀ y ∈ (O q s).support,m y.2≤m s+1)
    {prog : Split.Prog Q R A} {t : ℕ}
    (cost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog t) :
    ∀ s,∀ y ∈ (ProbOracleComp.runWith O prog s).support,m y.2≤m s+t := by
  induction cost with
  | pure a n => intro s y hy;simpa using (PMF.mem_support_pure_iff ..).1 hy ▸ (show m s≤m s+n by omega)
  | liftBind op cont n hc ih =>
    intro s y hy
    cases op with
    | inl k =>
      have eq : ProbOracleComp.runWith O (OracleComp.query (Sum.inl k) >>= cont : Split.Prog Q R A) s =
          (ProbComp.unifOracle k).bind fun i => ProbOracleComp.runWith O (cont i) s :=
        Split.runWith_liftBind_inl O k cont s
      rw [eq] at hy
      obtain ⟨i,hi,hr⟩ := (PMF.mem_support_bind_iff ..).1 hy
      exact ih i s y hr
    | inr q =>
      have eq : ProbOracleComp.runWith O (OracleComp.query (Sum.inr q) >>= cont : Split.Prog Q R A) s =
          (O q s).bind fun rs => ProbOracleComp.runWith O (cont rs.1) rs.2 :=
        Split.runWith_liftBind_inr O q cont s
      rw [eq] at hy
      obtain ⟨z,hz,hr⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have h₁ := ih z.1 z.2 y hr
      have h₂ := inc q s z hz
      simp only [Sum.elim_inr] at *
      omega

theorem bounded (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    ∀ r ∈ (simulate atk n sign dec A input).support,slots r.2≤A.time := by
  let O (q : Fin atk.channels.length × W) := handler atk n sign dec (atk.channels.get q.1,q.2)
  have raw := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  have cost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time input) A.time := raw.of_le (fun q => by rcases q with _|_ <;> simp)
  have h := growth O slots (fun q s => step atk n sign dec _ s) cost {}
  rw [show slots {}=0 from rfl,Nat.zero_add] at h
  exact h

theorem storage (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input vk saved : W) :
    ∀ r ∈ (simulate atk n sign dec A input).support,
      (packet vk saved r.2).length≤2*(vk.length+saved.length)+2*A.time*(2*n+5)+8 := by
  intro r hr
  have v := SigChallengeIDSessionInvariant.reachable atk n sign dec A input r hr
  have base := SigChallengeIDSessionInvariant.storage n r.2 vk saved v
  have delta : (packet vk saved r.2).length =
      (SigChallengeIDProverOpenPort.packet vk saved (SigChallengeIDVerifierJournal.journal r.2.verifiers) r.2).length+2 := by
    simp [packet,SigChallengeIDJournalFrame.word,SigChallengeIDProverOpenPort.packet,SigChallengeIDControlPorts.pack];omega
  have cap := bounded atk n sign dec A input r hr
  unfold slots at cap
  have db := Nat.mul_le_mul_right (2*(2*n+5)) cap
  rw [delta];nlinarith

end Foundations.SigChallengeIDSessionClock
