import Definitions.Def_Foundations_RSAFDHRangeROM

open Foundations Cslib ROM RSARevealExperiment RSARevealRange RSAFDHRangeROM

/-- Any randomized adaptive hash client restricted to a finite encoded domain has the same output law under the shared lazy random oracle as under an eager restricted RSA root table. The table returns the little-endian rank of each public RSA image with exactly zero statistical loss. -/
theorem solution {I α : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} [NeZero n] (e : ℕ) (h : ROM.Params) (lt : 2^h.outLen<n)
    (permutation : Function.Bijective (fun x : ZMod n => x^e))
    (code : I ↪ Word) (valid : ∀ j, (code j).length ≤ h.maxInput)
    (P : ProbOracleComp (fun _ : I => Word) α) :
    (ProbOracleComp.runWith (fun j => ROM.hash h true (code j)) P empty).map Prod.fst =
      (Probability.PMF.uniformOfFintype (Roots I e (interval (2^h.outLen) lt))).bind
        (fun xs => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun j => PMF.pure (List.ofFn (table h.outLen e lt permutation xs j)))) P) := by
  rw [lazy_eq_eager _ _ valid,Probability.PMF.pi_uniformOfFintype]
  rw [← Probability.PMF.uniformOfFintype_map_equiv
    (table (I := I) h.outLen e lt permutation),PMF.bind_map]
  rfl
