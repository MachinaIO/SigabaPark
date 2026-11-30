import Definitions.Def_Foundations_MerkleIndexedForger

/-! # Quantitative planting in the adaptive independent-slot Merkle game

The honest experiment runs the actual adversary and records its issued queries.
Both the public slot table and its resulting transcript enter the extractor.
For each guess the planted execution has exactly this same joint view, even
though the queried leaves were chosen adaptively. Averaging the extraction
event charges a factor Qd, including the zero-query transcript. -/
namespace Foundations.MerkleSlotExperiment
open Cslib Cslib.Probability.PMF MerkleTreeOracle MerkleSlotSimulation MerkleSlotKeys
open MerkleIndexedForger MerkleSlotExtraction
variable {I K S W C Coins : Type} [DecidableEq I] [Fintype Coins] [Nonempty Coins]

abbrev Attacker (I K W C : Type) := K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)

noncomputable def honestViews (gen : Coins → K × S) (fallback : K × S) (N : ℕ)
    (serial : K → W) (sign : S → I → W → C) (A : Attacker I K W C) : PMF (View I K W C) :=
  (uniformOfFintype (Fin N → Coins)).bind fun t =>
    let keys := pool gen fallback t
    (ProbOracleComp.runWith (honest keys serial sign) (record (A (keys 0).1) []) []).map
      (view fun j => (keys j).1)

noncomputable def planted (gen : Coins → K × S) (fallback : K × S) {N : ℕ} (g : Fin N)
    (serial : K → W) (sign : S → I → W → C) (A : Attacker I K W C) : PMF (View I K W C) :=
  (uniformOfFintype Coins).bind fun coin => (uniformOfFintype (Fin N → Coins)).bind fun t =>
    let keys := pool gen fallback t
    let pk := (gen coin).1
    let pub := fun j : ℕ => if j=g.val then pk else (keys j).1
    ((ProbOracleComp.runWith (host sign (gen coin).2)
      (driver keys pk g.val serial sign (record (A (pub 0)) []) []) ()).map Prod.fst).map (view pub)

theorem views (gen : Coins → K × S) (fallback : K × S) {N : ℕ} (g : Fin N)
    (serial : K → W) (sign : S → I → W → C) (A : Attacker I K W C) :
    planted gen fallback g serial sign A = honestViews gen fallback N serial sign A := by
  classical
  let runTable := fun (t : Fin N → Coins) =>
    let keys := pool gen fallback t
    (ProbOracleComp.runWith (honest keys serial sign) (record (A (keys 0).1) []) []).map
      (view fun j => (keys j).1)
  let μ := uniformOfFintype (Coins × (Fin N → Coins))
  have hperm := uniformOfFintype_map_equiv (perm (Coins := Coins) g)
  have exch : (μ.bind fun z => runTable (exchange g z).2) = μ.bind (fun z => runTable z.2) := by
    change μ.bind ((fun z => runTable z.2) ∘ (perm (Coins := Coins) g)) = _
    rw [← PMF.bind_map,hperm]
  calc
    _ = μ.bind (fun z => runTable (exchange g z).2) := by
      simp only [planted,μ,← uniformOfFintype_prod,PMF.bind_bind,PMF.bind_map,Function.comp_def]
      apply Probability.PMF.bind_congr_on_support
      intro coin _
      apply Probability.PMF.bind_congr_on_support
      intro t _
      rw [execution]
      let z := (coin,t)
      let keys := pool gen fallback (exchange g z).2
      have pair (seen : Visits I) (v : List I) :
          paired (pool gen fallback t) (gen coin).1 (gen coin).2 g.val seen v = keys (seen.idxOf v) := by
        simpa [paired,z,keys] using keyLaw gen fallback g z (seen.idxOf v)
      have pub (j : ℕ) : (if j=g.val then (gen coin).1 else (pool gen fallback t j).1) = (keys j).1 := by
        have hh := congrArg Prod.fst (keyLaw gen fallback g z j)
        by_cases h : j=g.val <;> simpa [h,z,keys] using hh
      have handlers : reference (pool gen fallback t) (gen coin).1 (gen coin).2 g.val serial sign =
          honest keys serial sign := by
        funext q seen
        simp only [reference,honest,funext (pair _)]
      rw [handlers,funext pub,pub 0]
    _ = _ := exch.trans (by simp [μ,← uniformOfFintype_prod,PMF.bind_bind,PMF.bind_map,Function.comp_def,
      honestViews,runTable,PMF.bind_const])

theorem reduction (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    ((honestViews gen fallback (Q*d) serial sign A).map (test (good serial verify d Q))) true ≤
      (Q*d : ℕ) * (((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (planted gen fallback g serial sign A).map (fun z => test (win serial verify z) g.val)) true) := by
  simp only [views]
  exact loss serial hinj verify d Q hd _

end Foundations.MerkleSlotExperiment
