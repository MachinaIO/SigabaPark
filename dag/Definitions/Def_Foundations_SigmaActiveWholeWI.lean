import Definitions.Def_Foundations_SigmaActivePhase

/-! # Witness independence for the terminal bit of the original active game
The private key is used only before begin. The saved configuration then resumes
with the public verifier, with its original unused source bits. -/
namespace Foundations.SigmaActiveWholeWI
open SigabaNeo Cslib SigmaProtocol SigmaActiveFiveGame SigmaActivePhase SigmaActiveTick
private theorem keyStep (d : ID.Params) (I : Impl ID.sig) (vk l r : W) (q : Q)
    (s : ID.GameState) (on : s.impersonating=true) :
    active d I vk l q s=active d I vk r q s := by
  obtain ⟨j,w⟩ := q
  fin_cases j <;> simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,on]

theorem continuation (A : Machine 5) (x : W) (d : ID.Params) (I : Impl ID.sig) (vk l r : W)
    (bits : W) (cfg : Cfg A x) (s : ID.GameState) (on : s.impersonating=true) :
    eval A x (active d I vk l) ID.GameState.won bits cfg s =
      eval A x (active d I vk r) ID.GameState.won bits cfg s := by
  induction bits generalizing cfg s with
  | nil => rfl
  | cons b bs ih =>
    simp only [eval]
    split
    · rfl
    · split
      · exact ih _ _ on
      · rw [keyStep d I vk l r _ s on]
        apply Probability.PMF.bind_congr_on_support
        intro v hv
        exact ih _ _ (post_on d I vk r _ s on v hv)

theorem independent {R : Relation} (p : Params) (J : Impl sig) (hv : SpecialHVZK R p J)
    (d : ID.Params) (I : Impl ID.sig) (vk l r : W) (x x' : R.X) (y : R.Y)
    (law : SigmaActiveRetirement.Laws d I l R p J x y)
    (law' : SigmaActiveRetirement.Laws d I r R p J x' y)
    (valid : R.rel x y) (valid' : R.rel x' y) (A : Machine 5) :
    SigmaOrPublicForkEvent.activeWin d I vk l A = SigmaOrPublicForkEvent.activeWin d I vk r A := by
  rw [game,game,SigmaActiveRetirement.private_view p J hv d I l r x x' y law law' valid valid' A]
  apply congrArg (PMF.bind _);funext s
  cases s with
  | none => rfl
  | some s => exact continuation A s.input d I vk l r s.bits s.cfg after rfl
end Foundations.SigmaActiveWholeWI
