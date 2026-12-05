import Definitions.Def_Foundations_SigChallengeIDSharedOpenPorts

/-! # A closed invariant for the native active-session reduction

A machine with clock T cannot allocate T slots and then issue another
query. Freezing the semantic host at that boundary leaves the whole run
unchanged and gives a genuinely closed bounded-state invariant for the
inliner, whose port hypotheses also cover states outside a particular run.
-/
namespace Foundations.SigChallengeIDCappedSessions
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigChallengeIDSession SigChallengeIDSessionClock
open SigChallengeIDControlPorts (W)
open SigChallengeIDSessionInvariant (valid)
open SigChallengeIDVerifierOpenPort (packet)
def Inv (n T : ℕ) (s : ID.GameState) := valid n s ∧ slots s≤T

noncomputable def oracle (atk : ID.Attack) (n T : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (q : Fin atk.channels.length × W) (s : ID.GameState) : PMF (W × ID.GameState) :=
  if slots s<T then handler atk n sig dec (atk.channels.get q.1,q.2) s else PMF.pure ([],s)

theorem agrees (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    simulate atk n sig dec A input=A.runWith (oracle atk n A.time sig dec) input {} := by
  have raw := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  have cost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time input) A.time := raw.of_le (fun q => by rcases q with _|_ <;> simp)
  exact PKE.runWith_congr_budget _ _ slots A.time (fun q s hs => (if_pos hs).symm)
    (fun q s => step atk n sig dec _ s) cost {} (by simp [slots])

theorem preserved (atk : ID.Attack) (n T : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (q : Fin atk.channels.length × W) (s : ID.GameState) (h : Inv n T s) :
    ∀ x ∈ (oracle atk n T sig dec q s).support,Inv n T x.2 := by
  unfold oracle
  split
  next small =>
    intro x hx
    exact ⟨SigChallengeIDSessionInvariant.preserved _ _ _ _ _ _ h.1 x hx,
      (step _ _ _ _ _ _ x hx).trans (by omega)⟩
  next =>
    intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    exact h

theorem packet_size (n T : ℕ) (s : ID.GameState) (vk saved : W) (h : Inv n T s) :
    (packet vk saved s).length≤2*(vk.length+saved.length)+2*T*(2*n+5)+8 := by
  have base := SigChallengeIDSessionInvariant.storage n s vk saved h.1
  have delta : (packet vk saved s).length =
      (SigChallengeIDProverOpenPort.packet vk saved (SigChallengeIDVerifierJournal.journal s.verifiers) s).length+2 := by
    simp [packet,SigChallengeIDJournalFrame.word,SigChallengeIDProverOpenPort.packet,SigChallengeIDControlPorts.pack];omega
  have cap := h.2
  unfold slots at cap
  have db := Nat.mul_le_mul_right (2*(2*n+5)) cap
  rw [delta];nlinarith

theorem outputs (atk : ID.Attack) (n T Z : ℕ) (sig : W → PMF W) (dec : W → W → PMF W)
    (hs : ∀ c,∀ z ∈ (sig c).support,z.length≤Z) (q : Fin atk.channels.length × W) (s : ID.GameState)
    (h : Inv n T s) :
    ∀ r ∈ (oracle atk n T sig dec q s).support,r.1.length≤2*T+2*n+Z+2 := by
  have cap := h.2
  unfold slots at cap
  unfold oracle handler prove finish
  repeat' split
  all_goals intro x hx
  all_goals first
    | obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals first
    | have w := BitString.length_of_mem_support_uniformList ha
      simp [encodeTuple_cons,encodeTuple_nil,unary,w] <;> omega
    | exact (hs _ _ ha).trans (by omega)
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; simp
    | simp [encodeTuple_cons,encodeTuple_nil,unary,encBit] <;> omega

end Foundations.SigChallengeIDCappedSessions
