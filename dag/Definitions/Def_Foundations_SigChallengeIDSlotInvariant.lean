import Definitions.Def_Foundations_SigChallengeIDSlotClosing

/-! # Session occupancy refinement for the identification game

The representation relation is equality with the live-bit projection of the
game's actual list of optional continuations. Both allocation and retirement
preserve this relation for prover payloads and verifier challenge/phase pairs.
The closing port handles arbitrary words, including malformed unary indices.
-/
namespace Foundations.SigChallengeIDSlotInvariant
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W port)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDSlotClosing (result bank program)

def transition {α : Type} (slots : List (Option α)) (idx : W) : W × List (Option α) :=
  match ID.decodeIndex idx with
  | none => ([],slots)
  | some i => if (slots.getD i none).isSome then ([true],slots.set i none) else ([],slots)

theorem indexed {α : Type} (slots : List (Option α)) (i : ℕ) (old pre : W) :
    result old pre (unary i) (bits slots) =
      if (slots.getD i none).isSome then ([true],pre++bits (slots.set i none)) else ([],old) := by
  induction i generalizing slots pre with
  | zero =>
    cases slots with
    | nil => rfl
    | cons x xs => cases x <;> simp [bits,unary,result,List.getD_eq_getElem?_getD]
  | succ i ih =>
    cases slots with
    | nil => simp [bits,unary,List.replicate_succ,result,List.getD_eq_getElem?_getD]
    | cons x xs =>
      change result old (pre++[x.isSome]) (unary i) (bits xs) = _
      rw [ih]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.set_cons_succ]
      split <;> simp [bits,List.append_assoc]

theorem malformed (idx rest old pre : W) (h : idx≠unary idx.length) : result old pre idx rest=([],old) := by
  induction idx generalizing rest pre with
  | nil => exact False.elim (h rfl)
  | cons b idx ih =>
    cases b
    · cases rest <;> rfl
    · cases rest with
      | nil => rfl
      | cons c cs => exact ih cs (pre++[c]) (fun he => h (by simp [unary,List.replicate_succ] at he ⊢;exact he))

theorem agrees {α : Type} (slots : List (Option α)) (idx : W) :
    result (bits slots) [] idx (bits slots) =
      ((transition slots idx).1,bits (transition slots idx).2) := by
  unfold transition ID.decodeIndex
  by_cases h : idx=unary idx.length
  · simp only [if_pos h]
    conv_lhs => arg 3;rw [h]
    rw [indexed]
    split <;> simp
  · simp [h,malformed _ _ _ _ h]

theorem retires {α U : Type} {ops : ℕ} (O : Fin ops × W → StateT U PMF W)
    (slots : List (Option α)) (idx : W) (B : ℕ) (hi : idx.length≤B) (hs : slots.length≤B) :
    Relay.FwdRuns O (port ops (program B) B) (bank idx [] (bits slots))
      (fun u => PMF.pure (bank idx (transition slots idx).1 (bits (transition slots idx).2),u)) := by
  simpa only [agrees] using SigChallengeIDSlotClosing.forwards O idx (bits slots) B hi (by simpa [bits] using hs)

end Foundations.SigChallengeIDSlotInvariant
