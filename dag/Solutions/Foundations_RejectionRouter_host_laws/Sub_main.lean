import Definitions.Def_Foundations_RejectionBudget

open SigabaNeo Foundations Foundations.RejectionRouter Foundations.RejectionBudget

theorem solution (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool)
    (k : List Bool) (A : Machine 2) :
    let x := Cipher.paramsWord p
    let rej := A.runWith (AuthenticatedRejection.oracle p impl one b true k) x ([],false)
    A.runWith (capped A.time one (cpaRequest p) (CPACipher.cpaOracle p (AE.enc p impl k) b))
        x ([],()) = rej.map (fun y => (y.1,y.2.1,())) ∧
    A.runWith (capped A.time one (CPACipher.lorPair p b) (AE.ciOracle p impl k))
        x ([],[]) = rej.map (fun y => (y.1,y.2.1,y.2.1)) := by
  dsimp only
  rw [cap_exact,cap_exact,cpa_run,ci_run]
  have he := CSKit.runWith_forget _ _ (forget_flag p impl one b k)
    (A.machine.runOracle A.time (Cipher.paramsWord p)) [] false
  change (A.runWith (AuthenticatedRejection.oracle p impl one b true k) _ _).map _ =
    A.runWith (localOracle p impl one b k) _ _ at he
  rw [← he, PMF.map_comp, PMF.map_comp]
  exact ⟨rfl,rfl⟩
