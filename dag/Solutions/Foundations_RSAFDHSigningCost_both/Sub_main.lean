import Definitions.Def_Foundations_RSAFDHSigningCost

open Foundations SigabaNeo Cslib ROM RSAFDHSigningCall RSAFDHSigningCost

/-- Uniform cost of the signing machines for both RSA-FDH ROM constructions. One polynomial charges the modulus and exponent widths, PRF implementation, message and hash lengths, before any parameters are selected. -/
theorem solution : ∃ K d : ℕ,∀ x : Input,
    (ordinary x.p.inLen x.w x.L x.E x.n x.d).cost+(salted x.p x.i x.k x.w x.L x.E x.n x.d).cost≤K*(size x+1)^d := by
  exact RSAFDHSigningCost.uniform 
