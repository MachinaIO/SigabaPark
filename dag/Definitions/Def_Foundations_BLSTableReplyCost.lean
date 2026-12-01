import Definitions.Def_Foundations_BLSTableReply

/-! # Uniform cost of the shared-table BLS group reply -/
namespace Foundations.BLSTableReplyCost
open SigabaNeo Cslib Pairing MerkleBounds ShamirRoot Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain
structure Args extends BLSLookupCost.Args where
  hash : Bool
  B : ℕ

noncomputable def size (i : Args) :=
  BLSLookupCost.size i.toArgs + i.B + CurvePoint.size i.p.val.curve +
    (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound

abbrev P := Poly size
theorem first_bound {f : Args → ℕ} {m : Args → Stage} (a : P f) (b : P (fun i => (m i).bound)) :
    P (fun i => (first (f i) (m i)).bound) := (((MerkleBounds.const 4).mul a).add (MerkleBounds.const _)).mul b

theorem lookup : P (fun i => (BLSRecognizedLookup.lookup i.p i.Q i.t i.L i.N).bound) := by
  obtain ⟨c,d,h⟩ := BLSLookupCost.lookup_cost
  exact ⟨c,d,fun i => (h i.toArgs).trans (by gcongr;unfold size;omega)⟩

theorem source {f : Args → ℕ} (hf : P f) : P (fun i => (BLSSourceReply.stage i.p i.hash (f i)).bound) := by
  have curve : P (fun i : Args => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) :=
    linear (by intro i;unfold size;omega)
  have pts (n : ℕ) : P (fun i : Args => (i.p.val.g1 n).length) := by
    apply linear; intro i
    rw [show (i.p.val.g1 n).length=CurvePoint.size i.p.val.curve from CurvePoint.point_len _ _]
    unfold size;omega
  have req0 (b : Bool) : P (fun i : Args => (BLSSourceReply.request i.p b (f i)).bound) := by
    have z := pts 0
    have o := pts 1
    cases b <;> simp only [BLSSourceReply.request,Bool.false_eq_true,ite_false,ite_true,tuple,cat,lit,framed,test,field,slice,
      List.length_cons,List.length_nil]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have req := ((req0 true).add (req0 false)).of_le (f := fun i : Args => (BLSSourceReply.request i.p i.hash (f i)).bound)
    (fun i => by cases i.hash <;> omega)
  have prep : P (fun i : Args => (route (f i) [1,2,3,4] (BLSSourceReply.request i.p i.hash (f i))).bound) := by
    simp only [route,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let mid := fun i : Args => first (route (f i) [1,2,3,4] (BLSSourceReply.request i.p i.hash (f i))).bound
      (CurveScalar.machine i.p.val.curve i.p.val.q.log2)
  have hmid : P (fun i => (mid i).bound) := first_bound prep curve
  have last : P (fun i => (route (mid i).bound [1,2] (blank 2 (lit []) (field (mid i).bound 1))).bound) := by
    simp only [route,blank,lit,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact GQCost.sqStage prep (GQCost.sqStage hmid last)

theorem uniform : ∃ K d : ℕ, ∀ i : Args,
    (BLSTableReply.stage i.p i.hash i.Q i.t i.L i.N i.B).M.cost ≤ K*(size i+1)^d := by
  have hb : P Args.B := linear (by intro i; unfold size;omega)
  let read := fun i : Args => first i.B (BLSRecognizedLookup.lookup i.p i.Q i.t i.L i.N)
  have rd : P (fun i => (read i).bound) := first_bound hb lookup
  let unpack := fun i : Args => BLSPrivateLookup.unpack (read i).bound
  have un : P (fun i => (unpack i).bound) := by
    simp only [unpack,BLSPrivateLookup.unpack,route,BLSPrivateLookup.flatten,tuple,cat,lit,framed,field,slice,
      List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let prep := fun i : Args => route (unpack i).bound [1,2,3,4,5] (BLSTableReply.assemble (unpack i).bound)
  have hp : P (fun i => (prep i).bound) := by
    simp only [prep,route,BLSTableReply.assemble,tuple,cat,lit,framed,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have allStages : P (fun i => (BLSTableReply.stage i.p i.hash i.Q i.t i.L i.N i.B).bound) :=
    GQCost.sqStage rd (GQCost.sqStage un (GQCost.sqStage hp (first_bound hp (source hp))))
  obtain ⟨K,d,h⟩ := allStages
  exact ⟨K,d,fun i => (Stage.cost _).trans (h i)⟩

end Foundations.BLSTableReplyCost
