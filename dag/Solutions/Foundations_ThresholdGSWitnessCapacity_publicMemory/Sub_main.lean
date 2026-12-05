import Definitions.Def_Foundations_ThresholdGSWitnessCapacity

open Foundations Foundations.ThresholdGSWitnessCapacity
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSWitnessSession
variable {σ : Type}

theorem solution (Q w L : ℕ) (O : Host σ) (js : List Job) (s : σ)
    (bound : ∀ q st r,r∈(O (0,q) st).support → r.1.length≤L)
    (ok : ∀ j∈js,j.1.length=Q ∧ j.2.length=w) :
    let B := capacity Q w L js.length
    (ThresholdGSWitnessBatch.machine Q w B js.length (store js []).length L).runWith O (store js []) s=calls O js [] s := by
  exact Foundations.ThresholdGSWitnessCapacity.physical Q w L O js s bound ok
