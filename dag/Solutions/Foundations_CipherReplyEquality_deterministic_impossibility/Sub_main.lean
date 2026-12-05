import Definitions.Def_Foundations_CipherReplyEquality

open Foundations SigabaNeo Cslib Foundations.CipherReplyEquality

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) (hc : Cipher.Correct p I)
    (det : (I.machine Cipher.Alg.enc).Deterministic) (x y : W)
    (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y) (hl : x.length=y.length) (ne : x≠y) :
    let A := probe p I x y
    let K := HashExtensionProbe.budget (4*x.length+2) (I.machine Cipher.Alg.enc).time
    A.cost≤K ∧ outputsOne (CPACipher.cpaExp p (Cipher.enc p I) false A)=1 ∧
      outputsOne (CPACipher.cpaExp p (Cipher.enc p I) true A)=0 ∧ (2^p.secBits>K → ¬CPACipher.CPASecure p I) := by
  exact CipherReplyEquality.bound p I hc det x y hx hy hl ne
