import Definitions.Def_Foundations_PasswordCaptureLaw

open Foundations SigabaNeo

theorem solution
    (p : ID.Params) (n m k : ℕ) (hash : Machine) (digest : List Bool → List Bool)
    (law : ∀ w, w.length=n → hash.run w = PMF.pure (digest w))
    (width : ∀ w, w.length=n → (digest w).length=m)
    (hard : (PasswordID.inversion n digest).HardAt k)
    (budget : (2 : ℝ)^p.secBits * (PasswordCapture.overhead *
      (PasswordMoves.paramLen p+6*m+5)^2 : ℕ) ≤ 2^k) :
    let I := PasswordProtocol.implementation p n m hash
    ID.Correct p I ∧ ID.Secure p I ID.Attack.direct ∧ ID.cost I ≤ PasswordProtocol.costBound p n m hash.cost := by
  exact ⟨PasswordReachable.correct (PasswordProtocol.protocol p n m hash digest law width),
    PasswordCapture.direct_secure p n m k hash digest law width hard budget,PasswordProtocol.cost ..⟩
