import Definitions.Def_Foundations_TripleIdealCipherAlignment

/-! Independently uniform layer labelings realize the three correlated oracles
whose product is the frozen standard permutation, in both query directions. -/
namespace Foundations.TripleIdealCipher.Layers
open Cslib.Probability.PMF
abbrev Three (X : Type) := Equiv.Perm X × Equiv.Perm X × Equiv.Perm X

def coordinates {X : Type} : Three X ≃ Three X where
  toFun s := ((s.1.trans s.2.1.symm),s.2.1.trans s.2.2.symm,s.2.2)
  invFun p := (p.1.trans (p.2.1.trans p.2.2),p.2.1.trans p.2.2,p.2.2)
  left_inv := by
    rintro ⟨a,b,c⟩
    apply Prod.ext
    · ext x; simp
    · apply Prod.ext
      · ext x; simp
      · rfl
  right_inv := by
    rintro ⟨a,b,c⟩
    apply Prod.ext
    · ext x; simp
    · apply Prod.ext
      · ext x; simp
      · rfl

def enforce {X : Type} (S : Equiv.Perm X) (p : Three X) : Three X :=
  (p.1,p.2.1,(p.1.trans p.2.1).symm.trans S)

def fromLayers {X : Type} (S : Equiv.Perm X) (s : Three X) : Three X :=
  (s.1.trans s.2.1.symm,s.2.1.trans s.2.2.symm,(s.2.2.trans s.1.symm).trans S)

theorem exact_law {X : Type} [Fintype X] [DecidableEq X] (S : Equiv.Perm X) :
    (uniformOfFintype (Three X)).map (enforce S) =
      (uniformOfFintype (Three X)).map (fromLayers S) := by
  conv_lhs => rw [← uniformOfFintype_map_equiv (coordinates (X := X)),PMF.map_comp]
  congr 1
  funext s
  obtain ⟨a,b,c⟩ := s
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  ext x
  simp [enforce,fromLayers,coordinates]

end Foundations.TripleIdealCipher.Layers
