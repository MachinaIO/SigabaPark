import Definitions.Def_Foundations_SigmaOrResponse

open SigabaNeo Foundations Foundations.SigmaShares Foundations.SigmaORView Foundations.SigmaOrResponse

/-- The real branch receives the complementary challenge, and the saved simulated response is assembled with the disclosed left share. -/
theorem solution (left : Bool) (h a b k : ℕ) (M : Machine) (d x y c : Wd)
    (hd : d.length=h) (hx : x.length=a) (hy : y.length=b) (hc : c.length=h)
    (hk : ∀ z∈(M.run (SigmaShares.request (if left then x else y) (OTP.xorWord c d))).support,z.length=k) :
    (respond left h a b k M).M.run (encodeTuple [d,x,y,c]) =
      (M.run (SigmaShares.request (if left then x else y) (OTP.xorWord c d))).map (res left d (OTP.xorWord c d) x y) := by
  exact Foundations.SigmaOrResponse.run_response left h a b k M d x y c hd hx hy hc hk
