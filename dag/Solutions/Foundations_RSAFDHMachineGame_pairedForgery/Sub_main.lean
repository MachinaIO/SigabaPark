import Definitions.Def_Foundations_RSAFDHMachineGame

open Foundations SigabaNeo Cslib ROM FDHMachineStrategy RSAFDHMachineGame

/-- Ideal-bit randomized RSA-FDH forgery in the eager ROM. The word machine has the same fresh-forgery event as the honest paired game used in the factor-two inversion reduction. -/
theorem solution {n : ℕ} [NeZero n] (m w L e : ℕ) (hb : 2^w<n) (other : Word → Word) (A : Machine 2) (input : Word)
    (xs : Msg m × Bool → ZMod n) (bits : Msg m → Bool) :
    let c := pair m w L hb other
    let ys := fun j b => xs (j,b)^e
    let v := RSAFDHBranch.signed (fun j b => xs (j,b)) bits
    (A.runWith (host c ys v) input []).map (fun r =>
      let a := c.candidate r.1
      decide (a.1∉r.2.map Prod.fst ∧ a.2.2^e=ys a.1 a.2.1)) =
    (uniformWord A.time).map (fun coins =>
      decide (RSAFDHPairedBound.honest e (strategy c A input coins) (A.time+1) xs bits=1)) := by
  exact RSAFDHMachineGame.paired m w L e hb other A input xs bits
