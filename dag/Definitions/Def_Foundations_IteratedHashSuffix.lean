import Definitions.Def_Foundations_CommonSuffixMixture
import Definitions.Def_Foundations_Impl_NMAC

/-! # Cascade collision testing by a common final block
Boneh–Shoup Corollary 7.5, p. 260. A cascade on at most L+1 blocks
admits the common-suffix multi-query probe on inputs of at most L blocks.
The cascade law implies the required preservation of collisions for all
valid keys, including when one of the two original inputs is empty. -/
namespace Foundations.IteratedHashSuffix
open SigabaNeo Cslib PrefixFreePRF HashExtensionPair HashExtensionBlock
theorem extension_law (p : PRF.Params) (ell bits : ℕ) (F : List Bool → List Bool → List Bool)
    (I : Impl PRF.sig) (law : NMAC.IsCascade p ell bits F I) :
    extendable (NMAC.cascadeParams p ell bits) I := by
  let c := NMAC.cascadeParams p ell bits
  intro k hk s t hs ht a ha eq
  have val (w : Msg) (hw : IsInput c w) : value c I k w = NMAC.cascade F k w := by
    have he := (pure_eval c I k w).choose_spec.symm.trans (law k w hk hw)
    have hm : value c I k w ∈ (PMF.pure (NMAC.cascade F k w)).support := by
      rw [← he]; simp [value]
    simpa using hm
  have valid (w : Msg) (hw : admissible c w) : IsInput c (w++[a]) := by
    refine ⟨by simpa using hw.2,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hw.1.2 _ h
    · obtain rfl := List.mem_singleton.mp h; exact ha
  change value c I k _ = value c I k _ at eq ⊢
  rw [val s hs.1,val t ht.1] at eq
  rw [val _ (valid s hs),val _ (valid t ht)]
  exact NMAC.cascade_extendable F k s t a eq

end Foundations.IteratedHashSuffix
