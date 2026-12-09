import Definitions.Def_Foundations_HKDFOutput

open Cslib Foundations Foundations.HKDFChain Cslib.Probability

theorem solution  {L q d : ℕ} (fit : L ≤ q*d) (hq : q ≤ 255)
    (info secretSalt : List Octet) (mac : Block d → List Octet → Block d)
    (extract : List Octet → List Octet → Block d) (source : PMF (List Octet))
    (D : (Fin L → Octet) → Bool) :
    let keys := source.map (extract secretSalt)
    let unif := PMF.uniformOfFintype (Block d)
    let rows := macRows hq info mac
    let expandTest := D ∘ bytes fit
    let keyTest := expandTest ∘ rows
    |test keys keyTest - test (PMF.uniformOfFintype (Fin L → Octet)) D| ≤
      |test keys keyTest - test unif keyTest| +
      |test (unif.map rows) expandTest - test (PMF.uniformOfFintype (Fin q → Row (Block d))) expandTest| := security fit hq info secretSalt mac extract source D
