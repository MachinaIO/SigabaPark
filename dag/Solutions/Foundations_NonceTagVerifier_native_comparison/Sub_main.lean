import Definitions.Def_Foundations_NonceTagVerifier

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
open HashAuthTape (Word guarded guardedP guarded_shape guarded_run compareP cmp_shape cmp_out)
open HashAuthMachine (decoded sentinel decodeP run_decoded stageCost)
open Foundations.NonceTagVerifier

theorem solution (p : NonceMAC.Params) (M : Machine) (hd : M.Deterministic)
    (k m t v : Word) (hk : k.length=p.keyLen) (hm : NonceMAC.IsMsg p m) (hv : NonceMAC.IsNonce p v) :
    NonceMAC.accepts p (impl p M hd) k m t v = (NonceMAC.sign p (impl p M hd) k m v).map
      (fun u => decide (u=t)) := by
  exact Foundations.NonceTagVerifier.comparison p M hd k m t v hk hm hv
