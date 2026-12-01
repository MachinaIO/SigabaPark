import Definitions.Def_Foundations_HomScalarProtocol

/-! # Perfect Sigma security of the compiled homomorphism protocol
Boneh–Shoup, Theorem 19.12. The group sampler has the uniform law.
The extractor computes the scalar coefficients from the challenges and the
group order. All three properties concern the same implementation. -/
namespace Foundations.HomScalarPerfect
open SigabaNeo Cslib SigmaProtocol HomSigmaTape HomScalarOps
theorem package {G H : Type} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]
    (D : Encoding G H) (f : G →* H) (O : HomScalarExtraction.Ops) (p : Params)
    (width : p.chalLen=O.challenge)
    (laws : Operations D f (HomScalarExtraction.kit O (Nat.card H))
      (Probability.PMF.uniformOfFintype G))
    (least : 2^O.challenge≤(Nat.card G*Nat.card H).minFac) :
    let R := relation D f
    let J := HomScalarProtocol.J D f (HomScalarExtraction.kit O (Nat.card H)) p
    Correct R p J ∧ SpecialSound R p J ∧ SpecialHVZK R p J :=
  ⟨HomScalarProtocol.correct laws p width,HomScalarProtocol.sound O p width laws least,
    HomScalarProtocol.perfect laws p width rfl⟩
end Foundations.HomScalarPerfect
