import Definitions.Def_Foundations_OAEPImageValidity
/-! # Re-encryption guard for the general-TDF versions of OAEP and OAEP+

The trapdoor decryptor first computes x = I(c), then checks F(x) = c.
Only an accepted ciphertext reaches the shared ROM unpadding algorithm.
For a trapdoor permutation the guard is redundant on its declared ciphertext
space. The canonical RSA-SAEP+ construction retains its original domain. -/
namespace Foundations.OAEPGuard
open ROM
variable {X Y M : Type} [DecidableEq Y]
noncomputable def decrypt (F : X → Y) (I : Y → X) (unpad : X → ROM.Game (Option M)) (c : Y) :
    ROM.Game (Option M) := if F (I c)=c then unpad (I c) else pure none

theorem accepts_iff {F : X → Y} {I : Y → X} (inv : Function.LeftInverse I F) (c : Y) :
    F (I c)=c ↔ c∈Set.range F := by
  constructor
  · intro h;exact ⟨_,h⟩
  · rintro ⟨x,rfl⟩;rw [inv x]

theorem image {F : X → Y} {I : Y → X} (inv : Function.LeftInverse I F)
    (U : X → ROM.Game (Option M)) (x : X) : decrypt F I U (F x)=U x := by
  simp [decrypt,inv x]

theorem reject {F : X → Y} {I : Y → X} (U : X → ROM.Game (Option M))
    (c : Y) (hc : c∉Set.range F) (s : ROM.State) :
    decrypt F I U c s=PMF.pure (none,s) := by
  rw [decrypt,if_neg (fun he => hc ⟨I c,he⟩)];rfl

theorem permutation (e : X ≃ Y) (U : X → ROM.Game (Option M)) :
    decrypt e e.symm U = fun c => U (e.symm c) := by
  funext c;simp [decrypt]

theorem alternate {F : X → Y} (I : Y → X) (U : X → ROM.Game (Option M)) (y : Y) (s : ROM.State) :
    decrypt (OAEPImageValidity.tagged F) (OAEPImageValidity.inverse I) U (true,y) s =
      PMF.pure (none,s) :=
  reject _ _ (OAEPImageValidity.nonimage F y) _
end Foundations.OAEPGuard
