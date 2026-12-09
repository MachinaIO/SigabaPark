import Definitions.Def_Foundations_HKDFQueries

open Cslib Foundations Foundations.HKDFChain Cslib.Probability Cslib.OracleComp

theorem Foundations.HKDFChain.adaptive_hmac_expansion  {q d L : ℕ} (fit : L ≤ q*d) (hq : q ≤ 255) (hd : 0 < d)
    (info salt : List Octet) (hmac : List Octet → List Octet → Block d) (source : PMF (List Octet))
    (D : (Fin L → Octet) → Bool) :
    let mac := fun (k : Block d) => hmac (List.ofFn k)
    let keys := source.map (hmac salt)
    let unif := PMF.uniformOfFintype (Block d)
    let prfTest := D ∘ bytes fit
    let keyTest := fun k => D (eval (mac k) (expandProgram fit hq info))
    IsQueryBounded (expandProgram fit hq info) q ∧
    Function.Injective (fun p : Fin q × Option (Block d) => wire hq info p.1 p.2) ∧
    |test keys keyTest - test (PMF.uniformOfFintype (Fin L → Octet)) D| ≤
      |test keys keyTest - test unif keyTest| +
      |test (unif.map (macRows hq info mac)) prfTest -
        test (PMF.uniformOfFintype (Fin q → Row (Block d))) prfTest| := by sorry
