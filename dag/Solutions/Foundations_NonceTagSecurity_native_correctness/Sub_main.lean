import Definitions.Def_Foundations_NonceTagSecurity

open Foundations
open SigabaNeo Cslib NonceWordFilter NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open SigabaNeo.Lattices.Algo (dec)
open NonceTagMachine (system params)
open Foundations.NonceTagSecurity

theorem solution (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig) :
    NonceMAC.Correct (params p f) (system p f h eps H F) := by
  exact Foundations.NonceTagSecurity.correct p f h eps H F
