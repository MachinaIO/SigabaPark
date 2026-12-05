import Definitions.Def_Foundations_BLSAggregateHost
import Definitions.Def_Foundations_BLSAggregatePost
/-! # A closed native aggregate BLS co-CDH challenger machine -/
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
noncomputable def stages (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) : BLSClosedDriver.Stages (ops pop) :=
  let g := A.time
  let B := packet P Q L g
  let port := physical P code K R pop Q t L g
  let term := BLSAggregatePost.machine P code K R T pop Q t L (dict g M) (g+1) M B
  ⟨BLSAccess.setup g (BLSAggregateSetup.machine P pop Q t L),port,(BLSAccess.finish B term.M).M,
    read P,cap P Q L g,∑ o,(port o).time⟩
noncomputable def machine (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) :=
  BLSClosedDriver.machine (stages P code K R T pop Q t L M A) A
theorem few (pop : Bool) : ops pop ≤ 3 := by cases pop <;> decide
noncomputable def localResources (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) :=
  BLSClosedDriver.size ⟨ops pop,few pop,stages P code K R T pop Q t L M A,A⟩
theorem total_cost : ∃ C d : ℕ, ∀ {J : Type} [Fintype J] [DecidableEq J]
    (G : Certified.Params) (c : J ↪ Word) (K : Subgroup G) (R : Message c) (T : Transfer G)
    (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)),
    (machine G c K R T pop Q t L M A).cost ≤ C*(localResources G c K R T pop Q t L M A+1)^d := by
  obtain ⟨C,d,h⟩ := BLSClosedDriver.total
  refine ⟨C,d,?_⟩
  intro J _ _ G c K R T pop Q t L M A
  exact h ⟨ops pop,few pop,stages G c K R T pop Q t L M A,A⟩
end Foundations.BLSClosedAggregate
