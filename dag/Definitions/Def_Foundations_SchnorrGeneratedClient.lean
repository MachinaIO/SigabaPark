import Definitions.Def_Foundations_SchnorrGeneratedKey
/-! # The repeated Schnorr inverter on a raw group element
The machine supplies the native verifier, simulator, extractor and key header. -/
namespace Foundations.SchnorrGeneratedDL
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SchnorrGeneratedViews
open scoped ENNReal
noncomputable def machine (r : ℕ) (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (A : Machine 4) :=
  IDPublicWitness.build r (rel P) p (J P p t) d (I P p d t) A (sampler P p d t)
end Foundations.SchnorrGeneratedDL
