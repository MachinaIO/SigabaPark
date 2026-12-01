import Definitions.Def_Foundations_SchnorrGeneratedClient
/-! # Schnorr verification and simulation over the honest generator
Every supported key has a decoded group statement, the prescribed verifier,
a publicly sampled conversation of bounded width, and the stated sampling error. -/
namespace Foundations.SchnorrGeneratedLaws
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SchnorrGeneratedViews
open scoped ENNReal
variable (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
attribute [local irreducible] SchnorrGeneratedViews.sampler IDHonestReply.limit SchnorrIDM.IDImpl.implI
include hv
set_option maxRecDepth 8192
theorem decodedKey (k : W × W) (hk : k∈(ID.gen d (I P p d t)).support) :
    (rel P).encY (decode P hv k.1)=k.1 := by
  obtain ⟨a,_,rfl⟩ := key P p d t hv k hk
  rw [decoded];rfl
theorem verifier (cap : 2^p.chalLen≤P.q) (k : W × W) (hk : k∈(ID.gen d (I P p d t)).support) :
    IDDirectBridge.Laws d (I P p d t) p.chalLen k.1 (cutW P) (Accepting p (J P p t) (decode P hv k.1)) := by
  obtain ⟨a,_,rfl⟩ := key P p d t hv k hk
  exact law P p d t hv cap a
theorem defect (cap : 2^p.chalLen≤P.q) (k : W × W) (hk : k∈(ID.gen d (I P p d t)).support) :
    IDTranscriptError.Close (IDTranscript.transcript d (I P p d t) k.1 k.2)
      ((sampler P p d t).run (IDRelayGame.input d k.1)) ((P.q:ℝ≥0∞)/2^t) := by
  obtain ⟨a,ha,rfl⟩ := key P p d t hv k hk
  rw [sample P p d t hv cap a]
  exact honest_closeC hv (SchnorrIDM.IDImpl.lawsC (p:=d) (ℓ:=p.chalLen) (t:=t) hv) ha
theorem bounded (cap : 2^p.chalLen≤P.q) (k : W × W) (hk : k∈(ID.gen d (I P p d t)).support) :
    ∀w∈((sampler P p d t).run (IDRelayGame.input d k.1)).support,w.length ≤ IDHonestReply.limit (I P p d t) := by
  intro w hw
  obtain ⟨a,ha,rfl⟩ := key P p d t hv k hk
  exact fits P p d t hv cap a ha w hw
end Foundations.SchnorrGeneratedLaws
