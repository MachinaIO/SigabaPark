import Definitions.Def_Foundations_Game

/-! # One-message password identification
Boneh–Shoup v0.6, pp. 719–720, Figure 18.2 and Theorem 18.1. A password is a
uniform n-bit word. Setup hashes it using the supplied machine. The verifier checks
the submitted word's length, hashes it with the same machine, and compares the digest.
There is one prover message and no challenge. The direct adversary reads the public
digest and writes the message on its output tape. Its inversion cost is exactly its
original machine cost. The digest space may contain words of different lengths.
-/

namespace Foundations.PasswordID
open SigabaNeo

/-- Section 8.11 preimage search with the password domain enforced on candidate preimages. -/
noncomputable def inversion (n : ℕ) (digest : List Bool → List Bool) : Problem :=
  .search ((uniformWord n).map fun pw =>
    (digest pw, {w | w.length = n ∧ digest w = digest pw}))

/-- The single verifier decision after receiving the candidate password. -/
noncomputable def verify (n : ℕ) (hash : Machine) (vk guess : List Bool) : PMF Bool :=
  if guess.length = n then (hash.run guess).map (· == vk) else PMF.pure false

/-- Attack Game 18.1 specialized to the one-message protocol. -/
noncomputable def direct (n : ℕ) (hash A : Machine) : PMF Bool :=
  (uniformWord n).bind fun pw => (hash.run pw).bind fun vk =>
    (A.run vk).bind fun guess => verify n hash vk guess

end Foundations.PasswordID
