import Definitions.Def_Foundations_PRF
import CslibFrontier.Probability.Uniform
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# The tag transcript in the private-set-intersection protocol of §12.9

Alice indexes her own inputs by `Fin u`. Bob's inputs outside Alice's set
occupy `Fin v`. The indices `overlap` identify their intersection among
Alice's inputs. Bob transmits an unordered multiset of tags, retaining
multiplicities when different inputs happen to receive the same tag.
The simulator draws one independent m-bit tag at each of the u+v positions.
-/

namespace Foundations.IntersectionTagView

open Cslib

def view {u v m : ℕ} (overlap : Finset (Fin u))
    (t : Fin u ⊕ Fin v → BitString m) : (Fin u → BitString m) × Multiset (BitString m) :=
  (t ∘ Sum.inl, overlap.val.map (t ∘ Sum.inl) +
    (Finset.univ : Finset (Fin v)).val.map (t ∘ Sum.inr))

noncomputable def simulation {u : ℕ} (v m : ℕ) (overlap : Finset (Fin u)) :=
  (Probability.PMF.uniformOfFintype (Fin u ⊕ Fin v → BitString m)).map (view overlap)

noncomputable def ideal {u v n : ℕ} (m : ℕ) (overlap : Finset (Fin u))
    (ids : Fin u ⊕ Fin v → BitString n) :=
  (Probability.PMF.uniformOfFintype (PRF.Funs n m)).map fun f => view overlap (f ∘ ids)

end Foundations.IntersectionTagView
