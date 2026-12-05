import Definitions.Def_Foundations_NativeSaltedSignature

open Foundations Foundations.NativeSaltedSignature SigabaNeo
open Foundations.SaltedSignatureTape (W)

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (q : TCRHash.Params)
    (h : Impl TCRHash.sig) (b : ℕ) (sk m : W) (hp : (Signature.paramsWord p).length≤b)
    (hq : (TCRHash.paramsWord q).length≤b) (hk : q.keyLen≤b) (hs : sk.length≤b) (hm : m.length≤b) :
    (signer p s q h b).run (encodeTuple [m,sk]) =
      (RandomizedDigestSign.sign p s (digest q h) q.keyLen sk m).map fun z => encodeTuple [z.1,z.2] := by
  exact Foundations.NativeSaltedSignature.signs p s q h b sk m hp hq hk hs hm
