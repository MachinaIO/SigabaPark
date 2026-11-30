import Definitions.Def_Foundations_Impl_RSAHashChallengeLaw

open Foundations Foundations.RSA Foundations.RSAHashBridge

theorem solution (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) :
    ((modLaw rp h).bind fun pq => (uniformUnit (pq.1*pq.2)).map
      (fun x => (pq.1*pq.2,x^rp.e%(pq.1*pq.2)))) = publicIdeal rp h := by
  exact public_from_preimages rp h
