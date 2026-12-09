import Definitions.Def_Foundations_EncryptedCircuitMachines

/-! # Languages of the concrete tape relations for Examples 20.4–20.6 and range

The range verifier checks a supplied vector of public auxiliary commitments.
Quantifying it recovers precisely the integer range language, including d=0. -/
namespace Foundations.EncryptedCircuitMachines
open LinearSigma Generic ElGamalArithmeticSigma CommittedCircuitVector ElGamalRangeSigma SigmaCircuit
variable {q d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (g u : G) (hg : Function.Injective (fun a : ZMod q => a • g))

include hg

theorem encrypted_product (xw vw yw desc) (cs : Fin 3 → G × G) :
    (∃ w,(model g (productFormula (q:=q) g u) xw vw yw desc).rel.rel w cs) ↔
    ∃ (r a : Fin 3 → ZMod q), (∀ i,enc g u (r i) (a i)=cs i) ∧ a 2=a 1*a 0 :=
  (language g hg _ _ _ _ _ cs).trans (product_iff g u cs)

theorem encrypted_bit (xw vw yw desc) (c : G × G) :
    (∃ w,(model g (bitFormula (q:=q) g u) xw vw yw desc).rel.rel w c) ↔
    ∃ (r : ZMod q) (b : Bool),enc g u r (b.toNat : ZMod q)=c :=
  (language g hg _ _ _ _ _ c).trans (bit_iff g u c)

theorem encrypted_polynomial (a : Fin (d+1) → ZMod q) (xw vw yw desc) (c c' : G × G) :
    (∃ w,(model g (fun y : (G × G) × (G × G) => polynomialFormula g u y.1 y.2 a)
      xw vw yw desc).rel.rel w (c,c')) ↔
    ∃ r v s w : ZMod q, enc g u r v=c ∧ enc g u s w=c' ∧ w=∑ i,a i*v^i.val :=
  (language g hg _ _ _ _ _ (c,c')).trans (polynomial_iff g u c c' a)

omit hg
def rangeFamily (y : (G × G) × Aux G d) :=
  formula (rangeGates (q:=q) g u y.1.1 y.1.2) y.2

include hg
theorem range_language (xw vw yw desc) (v z : G) :
    (∃ a w,(model g (rangeFamily (q:=q) (d:=d) g u) xw vw yw desc).rel.rel w ((v,z),a)) ↔
      Lang (q:=q) g u v z d := by
  rw [← ElGamalRangeSigma.language]
  constructor
  · rintro ⟨a,w,hw⟩
    obtain ⟨x,hx⟩ := (language g hg _ _ _ _ _ ((v,z),a)).mp ⟨w,hw⟩
    exact ⟨_,projected g _ a x hx⟩
  · rintro ⟨x,hx⟩
    let F := rangeGates (q:=q) (d:=d) g u v z
    let a := aux g F x 0 (fun _ => 0)
    exact ⟨a,(language g hg (rangeFamily (q:=q) (d:=d) g u) _ _ _ _ ((v,z),a)).mpr
      ⟨_,extended g F hx 0 (fun _ => 0)⟩⟩

end Foundations.EncryptedCircuitMachines
