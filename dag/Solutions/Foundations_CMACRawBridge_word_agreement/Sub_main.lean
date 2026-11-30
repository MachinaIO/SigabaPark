import Definitions.Def_Foundations_CMACRawBridge

open Foundations
open SigabaNeo Cslib EncodedPRF StandardMACPadding PrefixCBCExpansion CMACRawParts
open CMACRawTape (full code)
open SigabaNeo.Tape
open Foundations.CMACRawBridge

theorem solution (n : ℕ) (hn : 0<n) (k : Bool → Block n) (q : List Bool) :
    code n (fun b => PRF.funWord (k b)) q =
      (DualFinalMask.enc k (classes hn (readParts n hn q))).flatMap PRF.funWord := by
  exact Foundations.CMACRawBridge.agreement n hn k q
