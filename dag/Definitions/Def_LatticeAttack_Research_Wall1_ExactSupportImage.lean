import Definitions.Def_LatticeAttack_Research_Wall1_ExactSupportReconstruction

set_option autoImplicit true

/-! Injective relabeling preserves exact-support extraction. -/
noncomputable section
namespace SigabaNeo.Wall1.ExactSupportReconstruction
open Finset
open scoped Classical

/-- Mobius support extraction is invariant under injective relabeling of its support. -/
theorem exactSupport_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : Finset β → ℝ)
    (g : α → β) (hg : Function.Injective g) (S : Finset α) :
    exactSupport f (S.image g) = exactSupport (fun A ↦ f (A.image g)) S := by
  unfold exactSupport
  rw [card_image_of_injective S hg, powerset_image,
    sum_image (fun A _ B _ h ↦ (Finset.image_injective hg) h)]
  congr 1
  apply sum_congr rfl
  intro A _
  rw [card_image_of_injective A hg]

end SigabaNeo.Wall1.ExactSupportReconstruction
#print axioms SigabaNeo.Wall1.ExactSupportReconstruction.exactSupport_image
