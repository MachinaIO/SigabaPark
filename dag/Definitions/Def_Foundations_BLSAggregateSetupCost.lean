import Definitions.Def_Foundations_BLSAggregateSetup
namespace Foundations.BLSAggregateSetupCost
open SigabaNeo Cslib Pairing MerkleBounds ShamirRoot BLSRouteCost BLSAggregateSetup
structure Args where
  p : Certified.Params
  Q : ℕ
  t : ℕ
  L : ℕ
noncomputable def size (i : Args) := i.p.val.curve.width+i.Q+i.t+i.L+
  BLSEntryMachine.widthOf (i.Q+1)+BLSEntryMachine.widthOf i.p.val.q+
  (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound
abbrev P := Poly size

theorem compose {α : Type} {s f : α → ℕ} (x : Args → α) (h : Poly s f) (hs : P (fun i => s (x i))) :
    P (fun i => f (x i)) := by
  obtain ⟨K,d,h⟩ := h
  exact ((const K).mul ((hs.add (const 1)).pow d)).of_le (fun i => h (x i))

theorem coords : P (fun i => i.p.val.curve.width) := linear (by intro i;unfold size;omega)
theorem key : P (fun i => BLSSingleCapacity.k i.p) := ((const 4).mul coords).add (const 1)
theorem point : P (fun i => BLSSingleCapacity.n i.p) := ((const 2).mul coords).add (const 1)
theorem q : P Args.Q := linear (by intro i;unfold size;omega)
theorem t : P Args.t := linear (by intro i;unfold size;omega)
theorem wide : P (fun i => BLSAggregateIndex.width i.p i.L) :=
  ((const 2).mul (((const 1).add key).add (linear (f:=Args.L) (by intro i;unfold size;omega)))).add (const 3)

def a (i : Args) : BLSLookupCost.Args := ⟨i.p,i.Q,i.t,BLSAggregateIndex.width i.p i.L,0⟩
theorem lookupSize : P (fun i => BLSLookupCost.size (a i)) := by
  have m : P (fun i => BLSEntryMachine.widthOf (i.Q+1)) := linear (by intro i;unfold size;omega)
  have n : P (fun i => BLSEntryMachine.widthOf i.p.val.q) := linear (by intro i;unfold size;omega)
  exact ((((m.add n).add t).add wide).add (const 0))
theorem lookup : P (fun i => (BLSRecognizedLookup.lookup i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) 0).bound) :=
  compose (s:=BLSLookupCost.size) (f:=fun i => (BLSRecognizedLookup.lookup i.p i.Q i.t i.L i.N).bound) a
    BLSLookupCost.lookup_cost lookupSize

theorem source : Controlled size (fun i b => BLSSourceReply.stage i.p false b) := by
  intro b hb
  let j (i : Args) : BLSTableReplyCost.Args := ⟨a i,false,b i⟩
  have curve : P (fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) :=
    linear (by intro i;unfold size;omega)
  have hj : P (fun i => BLSTableReplyCost.size (j i)) := ((lookupSize.add hb).add point).add curve
  exact compose (s:=BLSTableReplyCost.size) (f:=fun i => (BLSSourceReply.stage i.p i.hash i.B).bound) j
    (BLSTableReplyCost.source (linear (by intro i;unfold BLSTableReplyCost.size;omega))) hj

theorem total : ∃ K d : ℕ,∀ (i : Args) (pop : Bool),(machine i.p pop i.Q i.t i.L).cost ≤ K*(size i+1)^d := by
  obtain ⟨k,hk⟩ := BLSChallengeInstall.cost
  have hi : P (fun i => (install i.p i.Q).cost) :=
    ((const k).mul ((((point.add key).add q).add (const 1)).pow 2)).of_le fun i => hk ..
  have ht := hi.of_le (fun i => (install i.p i.Q).time_le_cost)
  have each (pop : Bool) : P (fun i => (machine i.p pop i.Q i.t i.L).cost) := by
    have hl : Controlled size (fun i _ => BLSRecognizedLookup.lookup i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) 0) := fun _ _ => lookup
    have hs : Controlled size (fun i b => setup i.p pop i.Q i.t i.L b) := chainP request_bound
      (chainP (firstP hl) (chainP openReply (chainP proofArg_bound (chainP (firstP source) (save_bound pop)))))
    have hst := (hs _ ht).of_le (fun i => (setup i.p pop i.Q i.t i.L (install i.p i.Q).time).cost)
    exact (((const 500000).mul hi).mul hst).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨K,d,h⟩ := (each true).add (each false)
  refine ⟨K,d,?_⟩
  intro i pop
  cases pop
  · exact (Nat.le_add_left ..).trans (h i)
  · exact (Nat.le_add_right ..).trans (h i)
end Foundations.BLSAggregateSetupCost
