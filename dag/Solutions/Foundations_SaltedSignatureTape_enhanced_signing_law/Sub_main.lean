import Definitions.Def_Foundations_SaltedSignatureTape

open Foundations Foundations.SaltedSignatureTape Cslib SigabaNeo

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (b k : ℕ)
    (H : Machine) (hash : W → W → W) (sk m : W)
    (eval : ∀ r, r.length=k → H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : k≤b) (hm : m.length≤b) (hs : sk.length≤b)
    (ht : H.time≤b) :
    (machine p s false b k H).run (encodeTuple [m,sk]) =
      (EnhancedDigestSignature.sign p s hash k sk m).map (fun z => encodeTuple [z.2,z.1]) := by
  exact Foundations.SaltedSignatureTape.enhanced p s b k H hash sk m eval hp hk hm hs ht
