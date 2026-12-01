import Definitions.Def_Foundations_ThresholdSpanPivotTape
import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Machine

/-! One clocked map loop updates the coefficients and the augmented right-hand
sides of arbitrarily many rows using a common pivot and prepared work items. -/
namespace Foundations.ThresholdSpanPivotBatch
open SigabaNeo Cslib CurveField ShamirRoot ThresholdSpanEliminate
open ThresholdSpanPivotTape (arg cell)
variable {q n : ℕ} [Fact q.Prime]

abbrev Col (n : ℕ) := Option (Fin n)
def entry (r : Row (ZMod q) n) : Col n → ZMod q := fun l => l.elim r.2 r.1
def item (r : Row (ZMod q) n) (j : Fin n) (z : Row (ZMod q) n × Col n) :=
  arg (r.1 j) (z.1.1 j) (entry r z.2) (entry z.1 z.2)
def result (r : Row (ZMod q) n) (j : Fin n) (z : Row (ZMod q) n × Col n) :=
  word q (entry (reduce r j z.1) z.2).val
noncomputable def batch (q L m : ℕ) :=
  GenericThresholdSig.MapTape.applyAll (cell q).M (GGMHM.idM (m*(2*W q+1))) L m

theorem run (r : Row (ZMod q) n) (j : Fin n) (hn : r.1 j≠0) (zs : List (Row (ZMod q) n × Col n))
    (L : ℕ) (fits : (encodeTuple (zs.map (item r j))).length≤L) :
    (batch q L zs.length).run (encodeTuple (zs.map (item r j)))=PMF.pure (encodeTuple (zs.map (result r j))) := by
  have one (z : Row (ZMod q) n × Col n) : (cell q).M.run (item r j z)=PMF.pure (result r j z) := by
    obtain ⟨s,_|l⟩ := z
    · exact ThresholdSpanPivotTape.run _ _ _ _ hn
    · exact ThresholdSpanPivotTape.row r s j l hn
  let xs := zs.map (item r j)
  have all : xs.map (cell q).M.run=(zs.map (result r j)).map PMF.pure := by
    simp [xs,List.map_map,Function.comp_def,one]
  have h := GenericThresholdSig.MapTape.applyAll_run (cell q).M (GGMHM.idM (zs.length*(2*W q+1))) xs L fits
  rw [show xs.length=zs.length from by simp [xs],all,GenericThresholdDec.seq_pure,PMF.pure_bind] at h
  apply h.trans
  apply GGMHM.run_idM
  apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  simp [result,word,AdditivePad.word]


theorem cost : ∃ K e : ℕ,∀ q L m : ℕ,(batch q L m).cost≤K*((cell q).bound+W q+L+m+1)^e := by
  let z := fun i : ℕ × ℕ × ℕ => (cell i.1).bound+W i.1+i.2.1+i.2.2
  have a : MerkleBounds.Poly z (fun i => (cell i.1).M.cost) := MerkleBounds.linear fun i => by
    have h := (cell i.1).cost;dsimp [z];omega
  have w : MerkleBounds.Poly z (fun i => W i.1) := MerkleBounds.linear fun i => by dsimp [z];omega
  have l : MerkleBounds.Poly z (fun i => i.2.1) := MerkleBounds.linear fun i => by dsimp [z];omega
  have m : MerkleBounds.Poly z (fun i => i.2.2) := MerkleBounds.linear fun i => by dsimp [z];omega
  have keep := ((MerkleBounds.const GGMHM.KM).mul (((m.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (i.2.2*(2*W i.1+1)))
  obtain ⟨K,e,h⟩ := GenericThresholdSig.BlameTape.map_cost a keep l m
  exact ⟨K,e,fun q L m => h (q,L,m)⟩

end Foundations.ThresholdSpanPivotBatch
