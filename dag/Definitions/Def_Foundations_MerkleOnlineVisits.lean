import Definitions.Def_Foundations_MerkleVisitInsert
/-! # Running all chronological table updates for an adaptive Merkle request
Each visit consumes the next pool entry, even a duplicate. The block inside
the fold is the native table append program and sees only the current table. -/
namespace Foundations.MerkleOnlineVisits
open SigabaNeo TDFExchange MerkleSlotSimulation MerkleVisitTable MerkleVisitInsert Cascade.RedLookup
abbrev W := List Bool
def tape (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) :=
  tableWord (rows pool pk g 0 seen)
def fields (pool : ℕ → W × W) (pk : W) (i : ℕ) (v : List W) (tab : W) :=
  [unary i,encodeTuple v,(pool i).1,(pool i).2,pk,tab]
noncomputable def assign (B g : ℕ) (pk : W) (pool : ℕ → W × W) : ℕ → W → Visits W → PMF W
  | _,tab,[] => PMF.pure tab
  | i,tab,v::vs => ((router (appendP B g).block).run (encodeTuple (fields pool pk i v tab))).bind fun next =>
      assign B g pk pool (i+1) next vs
def Fits (B g : ℕ) (pk : W) (pool : ℕ → W × W) (seen : Visits W) (todo : Visits W) : Prop :=
  ∀ pre v suf,todo=pre++v::suf → ∀ z∈fields pool pk (seen++pre).length v (tape pool pk g (seen++pre)), z.length≤B

theorem assigned (B g : ℕ) (pk : W) (pool : ℕ → W × W) (seen todo : Visits W) (guess : g≤B)
    (fit : Fits B g pk pool seen todo) :
    assign B g pk pool seen.length (tape pool pk g seen) todo=PMF.pure (tape pool pk g (seen++todo)) := by
  induction todo generalizing seen with
  | nil => simp [assign]
  | cons v vs ih =>
    have first:=fit [] v vs rfl
    simp only [List.append_nil] at first
    rw [assign,show (router (appendP B g).block).run (encodeTuple (fields pool pk seen.length v (tape pool pk g seen)))=_
        from insertion B g pool pk seen v guess first,PMF.pure_bind]
    have rest : Fits B g pk pool (seen++[v]) vs := by
      intro pre u suf eq
      simpa [List.append_assoc] using fit (v::pre) u suf (by simp [eq])
    simpa [tape,List.append_assoc] using ih (seen++[v]) rest
end Foundations.MerkleOnlineVisits
