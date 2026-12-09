import Definitions.Def_Foundations_AdaptiveOTPrivacy

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem solution {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig)
    (h : Cipher.SemanticallySecure p I) (m v : W) (hm : Cipher.IsMsg p m)
    (hv : Cipher.IsMsg p v) (hl : m.length=v.length) (side : PMF S) (test : S → Machine)
    (B : ℕ) (hb : ∀ s∈side.support, (test s).cost≤B) :
    |prob (hidden p I side test m) (· = [true]) - prob (hidden p I side test v) (· = [true])| ≤
    Real.sqrt ((CipherFixedQuery.factor I m.length : ℝ)*B/2^p.secBits) := by
  exact Foundations.AdaptiveOTSessions.unopened_bits p I h m v hm hv hl side test B hb
