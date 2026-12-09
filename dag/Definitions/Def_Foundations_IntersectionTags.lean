import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Honest output of the OPRF intersection protocol

Boneh–Shoup §12.9, p. 511. After honest oblivious evaluations Alice has a tag
for each of her elements. Bob sends the tags of his elements. An actual
intersection element always matches, while equal tags on distinct elements
can introduce a false positive.
-/

namespace Foundations.IntersectionTags

def result {X Y : Type} [DecidableEq Y] (tag : X → Y) (a b : Finset X) : Finset X :=
  a.filter fun x => tag x ∈ b.image tag

end Foundations.IntersectionTags
