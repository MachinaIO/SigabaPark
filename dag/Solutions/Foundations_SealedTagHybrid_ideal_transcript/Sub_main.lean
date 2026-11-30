import Definitions.Def_Foundations_SealedTagHybrid

open SigabaNeo Foundations Foundations.SealedTagHybrid

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (key : W) (ivBits tagBits pick : ℕ)
    (hlen : ∀ m, MAC.IsMsg p m → ∀ t ∈ (MAC.sign p I key m).support, t.length = tagBits)
    (A : Machine 1) (x : W) :
    A.runWith (oracle p I key ivBits tagBits pick false) x [] =
      A.runWith (oracle p I key ivBits tagBits pick true) x [] := by
  rw [same p I key ivBits tagBits pick hlen]
