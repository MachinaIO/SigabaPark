import Definitions.Def_Foundations_FeistelNativeSecurity

open Foundations SigabaNeo Cslib Foundations.FeistelThreeGame Foundations.FeistelNativeSecurity

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n)
    (hw : PRF.WellFormed (params s k n) I) (hf : PRF.Secure (params s k n) I)
    (level : ∀ T≤FeistelHybridChallenger.factor n*2^u,∀ j a,36*2^u*overhead u s k n I T j a≤2^s)
    (birthday : 4*(2:ℝ)^u*(statistical n (2^u))^2≤1) :
    BlockCipher.Secure (bcParams u k n) (FeistelThreeTape.impl u s k n I) := by
  exact FeistelNativeSecurity.secure u s k n I hn hw hf level birthday
