import Definitions.Def_Foundations_RejectionBudget

open SigabaNeo Foundations Foundations.RejectionRouter Foundations.RejectionBudget

theorem Foundations.RejectionRouter.host_laws (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool)
    (k : List Bool) (A : Machine 2) :
    let x := Cipher.paramsWord p
    let rej := A.runWith (AuthenticatedRejection.oracle p impl one b true k) x ([],false)
    A.runWith (capped A.time one (cpaRequest p) (CPACipher.cpaOracle p (AE.enc p impl k) b))
        x ([],()) = rej.map (fun y => (y.1,y.2.1,())) ∧
    A.runWith (capped A.time one (CPACipher.lorPair p b) (AE.ciOracle p impl k))
        x ([],[]) = rej.map (fun y => (y.1,y.2.1,y.2.1)) := by
  sorry
