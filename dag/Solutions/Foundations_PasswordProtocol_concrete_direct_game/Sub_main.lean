import Definitions.Def_Foundations_PasswordProtocol

open Foundations SigabaNeo

theorem solution
    (p : ID.Params) (n m : ℕ) (hash : Machine) (digest : List Bool → List Bool)
    (law : ∀ w, w.length=n → hash.run w = PMF.pure (digest w))
    (width : ∀ w, w.length=n → (digest w).length=m) :
    let I := PasswordProtocol.implementation p n m hash
    ID.Correct p I ∧ ID.cost I ≤ PasswordProtocol.costBound p n m hash.cost ∧
      ∀ A : Machine 3, prob (ID.exp p I ID.Attack.direct A) (fun r => r.2.won=true) ≤
        (PasswordChannels.guessLaw p n digest A true).toReal := by
  have h := PasswordProtocol.protocol p n m hash digest law width
  exact ⟨PasswordReachable.correct h,PasswordProtocol.cost ..,PasswordReachable.secure_law h⟩
