import Definitions.Def_Foundations_BLSAggregateReply
import Definitions.Def_Foundations_BLSAggregateSetupCost

/-! # Uniform cost of the private lookups and aggregate public reply -/
namespace Foundations.BLSAggregateReplyCost
open SigabaNeo Cslib Pairing MerkleBounds ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSRouteCost
structure Args extends BLSAggregateSetupCost.Args where
  N : ℕ
  B : ℕ
  msg : ROM.Word → Prop
  sub : ROM.Word → Prop
  r : BLSRecognition.Recognizer msg
  k : BLSRecognition.Recognizer sub
noncomputable def size (i : Args) := BLSAggregateSetupCost.size i.toArgs+i.N+i.B+i.k.machine.cost+i.r.machine.cost
abbrev P := Poly size
abbrev C := Controlled size
def arg (i : Args) : BLSLookupCost.Args := ⟨i.p,i.Q,i.t,BLSAggregateIndex.width i.p i.L,i.N⟩
theorem rebase {α : Type} {s f : α → ℕ} (x : Args → α) (h : Poly s f) (hs : P (fun i => s (x i))) :
    P (fun i => f (x i)) := by
  obtain ⟨K,d,h⟩ := h
  exact ((const K).mul ((hs.add (const 1)).pow d)).of_le (fun i => h (x i))
theorem fromSetup {f : BLSAggregateSetupCost.Args → ℕ} (h : Poly BLSAggregateSetupCost.size f) : P (fun i => f i.toArgs) :=
  rebase _ h (linear (by intro i;unfold size;omega))
theorem lookupSize : P (fun i => BLSLookupCost.size (arg i)) := by
  have h := (fromSetup BLSAggregateSetupCost.lookupSize).add (linear (f:=Args.N) (by intro i;unfold size;omega))
  simpa only [BLSLookupCost.size,arg,BLSAggregateSetupCost.a,Nat.add_zero] using h
theorem lookup : C (fun i _ => BLSRecognizedLookup.lookup i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) i.N) :=
  fun _ _ => rebase (s:=BLSLookupCost.size) (f:=fun i => (BLSRecognizedLookup.lookup i.p i.Q i.t i.L i.N).bound) arg BLSLookupCost.lookup_cost lookupSize
theorem sample : C (fun i b => BLSAggregateSample.machine i.p i.Q i.t (BLSAggregateIndex.width i.p i.L) i.N b) :=
  chainP BLSAggregateSample.start_bound (chainP (firstP lookup) (chainP BLSAggregateSample.flat_bound
    (chainP BLSAggregateSample.next_bound (chainP (firstP lookup) (chainP BLSAggregateSample.flat_bound BLSAggregateSample.answer_bound)))))
theorem source (hash : Bool) : C (fun i b => BLSSourceReply.stage i.p hash b) := by
  intro b hb
  let j (i : Args) : BLSTableReplyCost.Args := ⟨arg i,hash,b i⟩
  have cur : Poly BLSAggregateSetupCost.size (fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) :=
    linear (by intro i;unfold BLSAggregateSetupCost.size;omega)
  have hcur : P (fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) := fromSetup (f:=fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) cur
  have hs : P (fun i => BLSTableReplyCost.size (j i)) := ((lookupSize.add hb).add (fromSetup BLSAggregateSetupCost.point)).add hcur
  exact rebase (s:=BLSTableReplyCost.size) (f:=fun i => (BLSSourceReply.stage i.p i.hash i.B).bound) j
    (BLSTableReplyCost.source (f:=BLSTableReplyCost.Args.B) (linear (by intro i;unfold BLSTableReplyCost.size;omega)))
    hs
theorem cmp : C (fun i _ => GQTape.compareWords (BLSSingleCapacity.k i.p)) := fun _ _ =>
  GQCost.cmp_bound (fromSetup BLSAggregateSetupCost.key)
theorem prepare (pop : Bool) : C (fun i b => BLSAggregateReply.prepare i.p pop b) := by
  intro b hb
  have zero : P (fun i => (i.p.val.g1 0).length) :=
    (fromSetup BLSAggregateSetupCost.point).of_le fun i => (CurvePoint.point_len i.p.val.curve (i.p.val.curve.smul 0 i.p.val.curve.gen)).le
  cases pop <;> simp only [BLSAggregateReply.prepare,BLSAggregateReply.prepareW,route,tuple,framed,lit,cat,test,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem completed (pop hash : Bool) : C (fun i b => BLSAggregateReply.machine i.p pop hash i.Q i.t i.L i.N b) := by
  have un : C (fun _ b => BLSPrivateLookup.unpack b) := by
    intro b hb
    simp only [BLSPrivateLookup.unpack,BLSPrivateLookup.flatten,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have ar : C (fun _ b => route b [1,2,3,4,5] (BLSTableReply.assemble b)) := by
    intro b hb
    simp only [BLSTableReply.assemble,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact chainP BLSAggregateReply.compareArg_bound (chainP (firstP cmp) (chainP BLSAggregateReply.unbox_bound
    (chainP (prepare pop) (chainP (firstP sample) (chainP un (chainP ar (firstP (source hash))))))))
end Foundations.BLSAggregateReplyCost
