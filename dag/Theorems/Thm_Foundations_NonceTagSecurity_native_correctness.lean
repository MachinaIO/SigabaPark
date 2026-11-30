import Definitions.Def_Foundations_NonceTagSecurity

open Foundations
open SigabaNeo Cslib NonceWordFilter NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open SigabaNeo.Lattices.Algo (dec)
open NonceTagMachine (system params)
open Foundations.NonceTagSecurity

theorem Foundations.NonceTagSecurity.native_correctness (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig) :
    NonceMAC.Correct (params p f) (system p f h eps H F) := by
  sorry
