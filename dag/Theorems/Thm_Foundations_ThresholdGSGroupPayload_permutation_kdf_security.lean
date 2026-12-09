import Definitions.Def_Foundations_ThresholdGSGroupPayload

open Foundations Foundations.ThresholdGSGroupPayload
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull ThresholdGSReduction ThresholdGSTaggedDH
variable {q N : ℕ} [Fact q.Prime] {G D : Type} [CommGroup G] [Fintype G] [DecidableEq D]

/-- A permutation KDF on the shared group element and a multiplicative payload mask give threshold advantage at most twice the ordinary tagged-DH bound for the two reduction tests. -/
theorem Foundations.ThresholdGSGroupPayload.permutation_kdf_security (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (g : G) (hg : ∀ v : G,v^q=1) (tag : G → D → G) (kdf : G → Equiv.Perm G)
    (A : Adv q L G G G D) (ε : ℝ)
    (dh : ∀ b : Bool, let test := adversary p L g (cipher kdf) A b
      |(experiment (q:=q) g tag test false true).toReal-(experiment (q:=q) g tag test true true).toReal|≤ε) :
    let real := fun b => ((threshold p L (cipher kdf) tag (validTag (q:=q) g tag) g A b).map Prod.fst true).toReal
    |real false-real true|≤2*ε := by
  sorry
