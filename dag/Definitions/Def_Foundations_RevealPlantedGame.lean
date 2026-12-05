import Definitions.Def_Foundations_RevealCoordinate

/-! # Planted-coordinate inversion by a closed tape machine
The inverter splices its challenge image into the public input, answers all
adaptive reveals locally, and returns the candidate preimage. Honest wins
at the planted, unrevealed coordinate survive this simulation. -/
namespace Foundations.RevealPlantedGame
open SigabaNeo Turing Cslib Cslib.Probability.PMF TDFExchange
open RevealTapeDriver RevealCoordinate
open ThresholdFormulaLookup (Table lookup)
open scoped ENNReal

def block (i : W) (t : Table) := t.filter (fun z => z.1≠i)
theorem keep (hidden q : W) (h : q≠hidden) : ∀ t : Table,lookup q [] (block hidden t)=lookup q [] t
  | [] => rfl
  | (k,v)::t => by
    by_cases eq : k=hidden
    · subst k;simpa [block,lookup,h] using keep hidden q h t
    · simp only [block,List.filter_cons,decide_not,eq,decide_false,Bool.not_false,ite_true]
      change (if q=k then v else lookup q [] (block hidden t))=_
      rw [keep hidden q h t];rfl

noncomputable def inverter (A : Machine 1) (N R : ℕ) (t : Table) (hidden pre post : W) :=
  let V:=planted A N R (block hidden t) pre post
  V.andThenLin (router (SaltCollisionOutput.route A.time false).block)

theorem output (A : Machine 1) (N R : ℕ) (t : Table) (fit : Fits R t) (hidden pre post y : W)
    (hy : y.length≤N) : (inverter A N R t hidden pre post).run y =
      (A.runWith (logged (fun q => lookup q [] (block hidden t))) (pre++MultiTapeTM.frame y++post) []).map
        (fun z => SaltCollisionOutput.field false z.1) := by
  have legal : Fits R (block hidden t) := fun z hz => fit z (List.mem_filter.mp hz).1
  rw [inverter,Machine.run_andThenLin,plant _ _ _ _ legal _ _ _ hy,←projection,PMF.bind_map,←PMF.bind_pure_comp]
  apply bind_congr_on_support;intro z hz
  exact SaltCollisionOutput.law _ _ _ (StreamCipher.length_output_le A _ _ _ z hz)

noncomputable def score (f : W → W) (hidden y : W) (z : W × List W) :=
  decide (hidden∉z.2 ∧ SaltCollisionOutput.field true z.1=hidden ∧ f (SaltCollisionOutput.field false z.1)=y)

theorem advantage (A : Machine 1) (N R : ℕ) (t : Table) (fit : Fits R t) (f : W → W)
    (hidden pre post y : W) (hy : y.length≤N) :
    ((A.runWith (logged (fun q => lookup q [] t)) (pre++MultiTapeTM.frame y++post) []).map (score f hidden y)) true
    ≤ (((inverter A N R t hidden pre post).run y).map (fun v => decide (f v=y))) true := by
  rw [output _ _ _ _ fit _ _ _ _ hy,PMF.map_comp,PMF.map_apply,PMF.map_apply]
  apply tsum_le_tsum;intro z
  by_cases h : hidden∉z.2 ∧ SaltCollisionOutput.field true z.1=hidden ∧ f (SaltCollisionOutput.field false z.1)=y
  · have eq := atom (fun q => lookup q [] t) (fun q => lookup q [] (block hidden t)) z.2
      (fun q hq => (keep hidden q (fun e => h.1 (e ▸ hq)) t).symm)
      (A.machine.runOracle A.time (pre++MultiTapeTM.frame y++post)) z.1 []
    simp [score,h,h.2.2,Function.comp_def]
    simpa only [Machine.runWith,List.append_assoc] using eq.le
  · simp [score,h]

theorem cost (A : Machine 1) (N R B : ℕ) (t : Table) (h : ∀ z∈t,z.1.length+z.2.length≤B)
    (hidden pre post : W) :
    (inverter A N R t hidden pre post).cost≤
    500000*(500000*SessionSplice.cap N (pre.length+post.length)*
      (overhead A.time R (localCost A.time R (block hidden t).length B)*A.cost))*(routeK*(A.time+1)^4) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (SaltCollisionOutput.cost _ _)
  apply Nat.mul_le_mul_left
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (SessionSplice.insert_cost _ _ _ _ le_rfl))
    (RevealTapeDriver.cost _ _ _ _ (fun z hz => h z (List.mem_filter.mp hz).1))
end Foundations.RevealPlantedGame
