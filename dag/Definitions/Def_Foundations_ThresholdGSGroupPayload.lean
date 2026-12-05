import Definitions.Def_Foundations_ThresholdGSTaggedDH

/-! A concrete balanced derivation and payload for the tagged DH reduction.
For each ephemeral public key the derivation permutes the shared group
element. A uniform shared element therefore gives a uniform group mask. -/
namespace Foundations.ThresholdGSGroupPayload
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull ThresholdGSReduction ThresholdGSTaggedDH
variable {q N : ℕ} [Fact q.Prime] {G D : Type} [CommGroup G] [Fintype G] [DecidableEq D]

def cipher (kdf : G → Equiv.Perm G) : Cipher G G G G :=
  ⟨fun v z => kdf v z, fun k m => pure (k*m), fun k c => k⁻¹*c⟩

theorem fresh (kdf : G → Equiv.Perm G) (m : G) :
    (uniformOfFintype G).bind (fun k => ProbComp.eval ((cipher kdf).encrypt k m))=uniformOfFintype G := by
  simp only [cipher,ProbComp.eval_pure,PMF.bind_pure_comp]
  exact uniformOfFintype_map_equiv (Equiv.mulRight m)

theorem bound (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (g : G) (hg : ∀ v : G,v^q=1) (tag : G → D → G) (kdf : G → Equiv.Perm G)
    (A : Adv q L G G G D) (ε : ℝ)
    (dh : ∀ b : Bool, let test := adversary p L g (cipher kdf) A b
      |(experiment (q:=q) g tag test false true).toReal-(experiment (q:=q) g tag test true true).toReal|≤ε) :
    let real := fun b => ((threshold p L (cipher kdf) tag (validTag (q:=q) g tag) g A b).map Prod.fst true).toReal
    |real false-real true|≤2*ε := by
  have reduce := security p L hL g hg tag (cipher kdf)
    (fun v => uniformOfFintype_map_equiv (kdf v)) (fun m n => (fresh kdf m).trans (fresh kdf n).symm) A
  dsimp only at reduce dh ⊢
  linarith [dh false,dh true]

end Foundations.ThresholdGSGroupPayload
