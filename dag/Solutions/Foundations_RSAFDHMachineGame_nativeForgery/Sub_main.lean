import Definitions.Def_Foundations_RSAFDHMachineGame

open Foundations SigabaNeo Cslib ROM FDHMachineStrategy RSAFDHMachineGame RSAFDHWordDriver

/-- Word-machine forgery in the eager RSA-FDH ROM. The complete adaptive fresh-message event equals the finite-coin average of the exact forge event in the RSA inversion reduction. -/
theorem solution {n : ℕ} [NeZero n] (m w L e : ℕ) (hb : 2^w<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input : Word) (hash : Msg m → BitString w) :
    let c := plain (n:=n) m w L other
    let v := ((RSAFDHRangeROM.table w e hb perm).symm hash).val
    (A.runWith (host c hash v) input []).map (fun r =>
      let a := c.candidate r.1
      decide (a.1∉r.2.map Prod.fst ∧ a.2^e=((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w (hash a.1))).val)) =
    (uniformWord A.time).map (fun b => (forge w e hb perm (strategy c A input b) (A.time+1) hash).isSome) := by
  exact RSAFDHMachineGame.ordinary m w L e hb perm other A input hash
