import Definitions.Def_Foundations_NativeSaltedSignature

open Foundations Foundations.NativeSaltedSignature SigabaNeo
open Foundations.SaltedSignatureTape (W)

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (q : TCRHash.Params)
    (h : Impl TCRHash.sig) (b : ℕ) (pk m sig r : W) (hp : (Signature.paramsWord p).length≤b)
    (hq : (TCRHash.paramsWord q).length≤b) (hk : pk.length≤b) (hs : sig.length≤b)
    (hm : m.length≤b) (hr : r.length≤b) :
    (verifier p s q h b).run (encodeTuple [pk,m,sig,r]) = RandomizedDigestSign.verify p s (digest q h) pk m (sig,r) := by
  exact Foundations.NativeSaltedSignature.verifies p s q h b pk m sig r hp hq hk hs hm hr
