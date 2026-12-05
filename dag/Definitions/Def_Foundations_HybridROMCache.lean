import Definitions.Def_Foundations_Cascade_CacheLookup
import Definitions.Def_Foundations_ROMHashImpl

/-! # Clocked dictionary lookup for the local ROM in encapsulation reductions

The table grows with the number of public queries. It resides on a work tape;
the finite control depends only on the bounds. A hit with an empty value
retains a presence flag, distinct from a miss. -/
namespace Foundations.HybridROMCache
open SigabaNeo ROM Cascade.CacheLookup Cascade.RedLookup GGMHM
def entry (h : ROM.Params) := childBound h.maxInput h.outLen
def size (h : ROM.Params) (Q : ℕ) := inputBound h.maxInput (entry h) Q
def wire (T : ROM.Table) := tableWord (children T)
noncomputable def lookup (h : ROM.Params) (Q : ℕ) :=
  lookupM (entry h) Q (size h Q)
theorem find (T : ROM.Table) (x : Word) : GGM.look T x = T.lookup x := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rcases e with ⟨a,v⟩
    by_cases eq : a=x
    · simp [GGM.look,List.find?_cons,List.lookup,eq]
    · simpa [GGM.look,List.find?_cons,List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using ih

theorem run (h : ROM.Params) (Q : ℕ) (T : ROM.Table) (x : Word)
    (hx : x.length ≤ h.maxInput) (ht : T.length ≤ Q)
    (he : ∀ e∈T,e.1.length ≤ h.maxInput ∧ e.2.length ≤ h.outLen) :
    (lookup h Q).run (encodeTuple [x,wire T]) =
      PMF.pure (resultWord ((T.lookup x).map (false,·))) := by
  rw [← find]
  exact lookup_children hx ht he

theorem uniform : ∃ K : ℕ, ∀ (h : ROM.Params) (Q : ℕ),
    (lookup h Q).cost ≤ K*((h.maxInput+h.outLen+Q+1)^4) := by
  refine ⟨KM*1000000,?_⟩
  intro h Q
  apply (cost_lookupM ..).trans
  unfold size entry inputBound childBound
  ring_nf
  omega
end Foundations.HybridROMCache
