import Definitions.Def_Foundations_Sigma

/-! # Soundness experiment for Sigma protocols
Boneh-Shoup v0.6, Attack Game 20.1 and Theorem 20.1, p. 824.
Sample all private prover randomness before the independent public challenge. A pure
strategy specifies its statement, commitment and response as a function of the challenge.
Every distribution on these strategies is allowed, including computationally unbounded ones.
-/

namespace Foundations.SigmaSoundness

open SigabaNeo

structure Strategy (R : SigmaProtocol.Relation) where
  statement : R.Y
  commitment : List Bool
  respond : List Bool → List Bool

open Classical in
noncomputable def wins {R : SigmaProtocol.Relation} (p : SigmaProtocol.Params)
    (impl : Impl SigmaProtocol.sig) (a : Strategy R) (c : List Bool) : Bool :=
  decide (¬ R.InL a.statement ∧
    SigmaProtocol.Accepting p impl a.statement a.commitment c (a.respond c))

noncomputable def game {R : SigmaProtocol.Relation} (p : SigmaProtocol.Params)
    (impl : Impl SigmaProtocol.sig) (A : PMF (Strategy R)) : PMF Bool :=
  A.bind fun a => (uniformWord p.chalLen).map (wins p impl a)

end Foundations.SigmaSoundness
