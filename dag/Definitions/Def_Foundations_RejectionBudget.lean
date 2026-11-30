import Definitions.Def_Foundations_RejectionForward

/-! Concrete storage and resource certificates for the two routing
paths of Boneh–Shoup Theorem 9.1. At most one ciphertext enters the log per
query and a machine of clock T can make at most T queries. -/
namespace Foundations.RejectionBudget
open SigabaNeo Cslib RejectionRouter AuthenticatedRejection

noncomputable def capped {σ : Type} (T : ℕ) (one : Bool) (req : List Bool → Option (List Bool))
    (host : Fin 1 × List Bool → StateT σ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (History × σ) PMF (List Bool) := fun q s =>
  if s.1.length < T then route one req host q s else PMF.pure ([],s)

theorem growth {σ : Type} (one : Bool) (req : List Bool → Option (List Bool))
    (host : Fin 1 × List Bool → StateT σ PMF (List Bool)) (q : Fin 2 × List Bool)
    (s : History × σ) (r : List Bool × History × σ) (h : r ∈ (route one req host q s).support) :
    r.2.1 = s.1 ∨ r.2.1 = r.1 :: s.1 := by
  obtain ⟨cs,u⟩ := s
  simp only [route] at h
  split at h
  · split at h
    · obtain rfl : r = ([],cs,u) := by simpa using h
      exact Or.inl rfl
    · split at h
      · rw [PMF.support_map] at h
        obtain ⟨_,_,rfl⟩ := h
        exact Or.inr rfl
      · obtain rfl : r = ([],cs,u) := by simpa using h
        exact Or.inl rfl
  · obtain rfl : r = (rejectWord cs q.2,cs,u) := by simpa using h
    exact Or.inl rfl

theorem cap_exact {σ : Type} (one : Bool) (req : List Bool → Option (List Bool))
    (host : Fin 1 × List Bool → StateT σ PMF (List Bool)) (A : Machine 2) (x : List Bool) (s : σ) :
    A.runWith (capped A.time one req host) x ([],s) =
      A.runWith (route one req host) x ([],s) := by
  symm
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  apply PKE.runWith_congr_budget (route one req host) _ (fun y => y.1.length) A.time _ _
    (hb.of_le (fun _ => le_rfl)) ([],s) (by simp)
  · intro q t ht; simp [capped,ht]
  · intro q t y hy
    rcases growth one req host q t y hy with e | e <;> simp [e]

end Foundations.RejectionBudget

namespace Foundations.RejectionForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM

def prepCount (Q L : ℕ) := 5*Q + L + 4
def saveCount (L B : ℕ) := 5*L + 2*B + 7
def work (c M : ℕ) := c * (2*(M+c)+5)

theorem pcounts (Q L B : ℕ) :
    (prepare Q L).pcount = prepCount Q L ∧ (save L B).pcount = saveCount L B := by
  simp [prepare, save, prepCount, saveCount,pcount,pcount_frmN,DHM.pcount_emitW]
  omega

theorem resources (Q L B : ℕ) :
    (routine Q L B).time ≤ work (prepCount Q L) (cap Q L B) + queryTime Q L +
      work (saveCount L B) (cap Q L B) ∧
    Fintype.card (routine Q L B).State ≤ 60 * (prepCount Q L + saveCount L B) + 12 := by
  obtain ⟨h1,h2⟩ := pcounts Q L B
  constructor
  · change clock Q L B ≤ _
    unfold clock work
    have hp := timeBoundT_le_pcount _ (prep_lf Q L) (fun _ => cap Q L B) (fun _ => le_refl _)
    have hs := timeBoundT_le_pcount _ (save_lf L B) (fun _ => cap Q L B) (fun _ => le_refl _)
    rw [h1] at hp
    rw [h2] at hs
    omega
  · rw [routine,states_seqQ]
    change (prepare Q L).size + 12 + (save L B).size ≤ _
    have hp := DHM.size_le_of_loopFree (prep_lf Q L)
    have hs := DHM.size_le_of_loopFree (save_lf L B)
    rw [h1] at hp
    rw [h2] at hs
    omega

end Foundations.RejectionForward

namespace Foundations.RejectionTape
open SigabaNeo SigabaNeo.Tape MRoutine
theorem resource_states (W n B : ℕ) :
    Fintype.card (routine W n B).State ≤ 60 * (n*(8*W+8)+15) := by
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  change (program W n).size ≤ _
  simpa [count] using DHM.size_le_of_loopFree (loopFree W n)

end Foundations.RejectionTape
