import Definitions.Def_Foundations_SaltedVerificationTape

open Foundations Foundations.SaltedVerificationTape Cslib SigabaNeo
open Foundations.SaltedSignatureTape (W)

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine)
    (hash : W → W → W) (pk m sig r : W) (eval : H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : pk.length≤b) (hm : m.length≤b) (hs : sig.length≤b)
    (hr : r.length≤b) (ht : H.time≤b) :
    (machine p s mode b H).run (encodeTuple [pk,m,sig,r]) =
      if mode then RandomizedDigestSign.verify p s hash pk m (sig,r)
      else EnhancedDigestSignature.verify p s hash pk m (r,sig) := by
  exact Foundations.SaltedVerificationTape.law p s mode b H hash pk m sig r eval hp hk hm hs hr ht
