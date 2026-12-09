import Definitions.Def_Foundations_SigmaOrFork

open SigabaNeo Foundations Foundations.SigmaShares Foundations.SigmaOrFork

/-- For distinct global challenges the dispatcher runs a branch extractor on two distinct challenges. -/
theorem Foundations.SigmaOrFork.extractor_dispatch (u v h : ℕ) (M N : Machine) (x y c d e f : Wd) (hx : x.length=u) (hy : y.length=v)
    (hc : c.length=h) (hd : d.length=h) (he : e.length=h) (hf : f.length=h) (diff : c≠e) :
    (fork u v h M N).M.run (encodeTuple [x,y,c,d,e,f]) =
      (if d=f then N.run (packet y (OTP.xorWord c d) (OTP.xorWord e f)) else M.run (packet x d f)) ∧
      (if d=f then OTP.xorWord c d ≠ OTP.xorWord e f else d≠f) := by
  sorry
