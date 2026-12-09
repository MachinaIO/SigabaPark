import Definitions.Def_Foundations_CMACShortSecurity

open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
open CMACOneBlockSecurity (tag test trace)
open Foundations.CMACShortSecurity

theorem solution (n T : ℕ) (ht : T<n) (r : List Bool) (hr : r.length+1=n) (g : Block n → Block n) (x : Relay.WordLe T) :
    CMACCallerCorrect.tag n (Nat.zero_lt_of_lt ht) (r++[true]) (CBCFixedInputs.raw g) x.val n =
      PRF.funWord (tag (twice r hr) g (paddedWord n T ht x)) := by
  exact Foundations.CMACShortSecurity.word n T ht r hr g x
