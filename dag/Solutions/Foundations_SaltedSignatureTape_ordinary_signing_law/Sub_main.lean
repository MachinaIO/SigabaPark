import Definitions.Def_Foundations_SaltedSignatureTape

open Foundations Foundations.SaltedSignatureTape Cslib SigabaNeo

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (b k : ℕ)
    (H : Machine) (hash : W → W → W) (sk m : W)
    (eval : ∀ r, r.length=k → H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : k≤b) (hm : m.length≤b) (hs : sk.length≤b)
    (ht : H.time≤b) :
    (machine p s true b k H).run (encodeTuple [m,sk]) =
      (RandomizedDigestSign.sign p s hash k sk m).map (fun z => encodeTuple [z.1,z.2]) := by
  exact Foundations.SaltedSignatureTape.ordinary p s b k H hash sk m eval hp hk hm hs ht
