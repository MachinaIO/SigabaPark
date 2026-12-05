import Definitions.Def_Foundations_SigChallengeIDVerifierJournal
import Definitions.Def_Foundations_SigChallengeIDSlotInvariant
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # Shared reachable-state and storage invariant for active identification

Every live verifier has a challenge of the prescribed width. Opening a verifier
in the impersonation phase accounts for an attempt before its first finish;
consequently zero attempts excludes live impersonation rows. These facts hold
after arbitrary adversary interaction, including invalid and repeated requests.
The same representation bounds the length of the host packet by the numbers
of allocated sessions, the challenge width and the two public header fields.
-/
namespace Foundations.SigChallengeIDSessionInvariant
open SigabaNeo Cslib SigChallengeIDSession
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (row journal)

def valid (n : ℕ) (s : ID.GameState) : Prop :=
  (∀ c b, some (c,b) ∈ s.verifiers → c.length=n ∧ (b=true → 0<s.attempts)) ∧
  s.attempts≤s.verifiers.length

theorem initial (n : ℕ) : valid n {} := by simp [valid]

theorem insert (n : ℕ) (s : ID.GameState) (c : W) (hc : c.length=n) (h : valid n s) :
    valid n {s with verifiers := s.verifiers++[some (c,s.impersonating)], attempts := if s.impersonating then s.attempts+1 else s.attempts} := by
  rcases h with ⟨width,bound⟩
  constructor
  · intro v b hv
    rcases List.mem_append.mp hv with old|last
    · have a := width _ _ old
      exact ⟨a.1,fun hb => by have pos := a.2 hb; cases hp : s.impersonating <;> simp [hp,pos]⟩
    · have eq : (v,b)=(c,s.impersonating) := by simpa using last
      cases eq
      exact ⟨hc,fun hb => by simp [hb]⟩
  · simp;split <;> omega

theorem retire (n : ℕ) (s : ID.GameState) (i : ℕ) (win : Bool) (h : valid n s) :
    valid n {s with verifiers := s.verifiers.set i none,won := win} := by
  refine ⟨?_,by simpa using h.2⟩
  intro c b hc
  rcases List.mem_or_eq_of_mem_set hc with old|bad
  · exact h.1 _ _ old
  · contradiction

theorem preserved (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (q : Fin 6 × W) (s : ID.GameState) (h : valid n s) :
    ∀ x ∈ (handler atk n sign dec q s).support,valid n x.2 := by
  unfold handler prove finish
  repeat' split
  all_goals intro x hx
  all_goals first
    | obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  all_goals first
    | exact h
    | exact retire _ _ _ _ h
    | simpa [*] using insert n s a (BitString.length_of_mem_support_uniformList ha) h

theorem reachable (atk : ID.Attack) (n : ℕ) (sign : W → PMF W) (dec : W → W → PMF W)
    (A : Machine atk.channels.length) (input : W) :
    ∀ r ∈ (simulate atk n sign dec A input).support,valid n r.2 := by
  apply Split.support_runWith_inv _ (valid n) _ _ _ (initial n)
  intro q s hs
  exact preserved atk n sign dec _ s hs

theorem no_pending (n : ℕ) (s : ID.GameState) (h : valid n s) (hz : s.attempts=0) :
    s.attemptPending=false := by
  cases he : s.attemptPending with
  | false => rfl
  | true =>
    obtain ⟨v,hv,hp⟩ := List.any_eq_true.mp he
    cases v with
    | none => contradiction
    | some z =>
      have ha := (h.1 z.1 z.2 hv).2 (by simpa using hp)
      omega

theorem guards (n : ℕ) (s : ID.GameState) (h : valid n s) :
    ID.mayOpenVerifier ID.Attack.weakActive s=true ∧
    ID.mayOpenVerifier ID.Attack.active s=(s.impersonating && (s.attempts==0)) := by
  cases hp : s.impersonating <;> by_cases hz : s.attempts=0 <;>
    simp [ID.mayOpenVerifier,ID.Attack.weakActive,ID.Attack.active,hp,hz,
      fun (eq : s.attempts=0) => no_pending n s h eq]

theorem rows_length (xs : List SigChallengeIDVerifierJournal.Row) (n : ℕ)
    (hw : ∀ c b, some (c,b) ∈ xs → c.length=n) :
    (xs.flatMap row).length≤xs.length*(2*n+3) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have bound := ih (fun c b hc => hw c b (by simp [hc]))
    have one : (row x).length ≤ 2*n+3 := by
      cases x with
      | none => simp [row]
      | some z => obtain ⟨c,b⟩ := z; simp [row,hw c b (by simp)]
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.succ_mul xs.length]
    omega

theorem storage (n : ℕ) (s : ID.GameState) (vk saved : W) (h : valid n s) :
    (SigChallengeIDProverOpenPort.packet vk saved (journal s.verifiers) s).length ≤
      2*(vk.length+saved.length)+s.provers.length+2*s.verifiers.length*(2*n+5)+6 := by
  have rows := rows_length s.verifiers n (fun c b hc => (h.1 c b hc).1)
  simp [SigChallengeIDProverOpenPort.packet,SigChallengeIDControlPorts.pack,journal,unary,
    SigChallengeIDSlotOpening.bits]
  simp only [List.length_flatMap] at rows
  nlinarith

end Foundations.SigChallengeIDSessionInvariant
