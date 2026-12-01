import Definitions.Def_Foundations_BLSAggregateRecover

/-! # Uniform total cost of aggregate BLS multiplicity removal -/
namespace Foundations.BLSAggregateRecoverCost
open SigabaNeo Cslib Pairing ShamirRoot MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateRecover BLSRouteCost

abbrev Args := Certified.Params × ℕ
noncomputable def size (i : Args) := i.2+i.1.val.curve.width+width i.1+(BLSAggregateRecover.scalar i.1).bound
abbrev P := Poly size
theorem bits : P (fun i => i.1.val.curve.width) := linear (by intro i;unfold size;omega)
theorem scalarBits : P (fun i => width i.1) := linear (by intro i;unfold size;omega)
theorem normalized (r : Fin 40) : P (fun i => (BLSNormalize.writer i.1.val.curve.width r).bound) := by
  have w := bits
  have digit {off : Args → ℕ} (h : P off) : P (fun i => (BLSNormalize.digits r (off i) i.1.val.curve.width).bound) :=
    ((const 1).add (w.mul ((h.add w).add (const 10)))).of_le fun i => BLSNormalize.digits_bound ..
  have d₁ := digit (const 1)
  have d₂ := digit ((const 1).add w)
  simp only [BLSNormalize.writer,test,cat,lit,List.length_cons,List.length_nil,List.length_replicate]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem fieldCurve : P (fun i => (BLSAggregateRecover.scalar i.1).bound) := linear (by intro i;unfold size;omega)
theorem inverse : P (fun i => (BLSAggregateInverse.machine (width i.1) i.1.val.q).bound) := by
  have w := scalarBits
  apply GQCost.sqStage
  · apply GQCost.rt
    · simp only [RSAHashStages.bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero]
      exact ((const 2).mul w).add (const 1)
    · simp [BLSAggregateInverse.arguments,RSAHashWires.tuple,RSAHashWires.width]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  · exact (const _).mul (((w.add (w.add (const 1))).add (const 1)).pow 4)

theorem openCount : Controlled size (fun _ b => BLSAggregateRecover.openCount b) := by
  intro b hb
  simp only [BLSAggregateRecover.openCount,openCountW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem subtract : Controlled size (fun i b => BLSAggregateRecover.subtract i.1 b) := by
  intro b hb
  have w := scalarBits
  have h₂ := normalized 2
  have h₃ := normalized 3
  simp only [BLSAggregateRecover.subtract,subtractW,route,tuple,framed,lit,cat,field,slice,BLSAggregateRecover.bits,
    SigabaNeo.Lattices.Algo.length_toBits,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem scale : Controlled size (fun i b => BLSAggregateRecover.scale i.1 b) := by
  intro b hb
  have h₁ := normalized 1
  have hw : P (fun i => (canon i.1 (i.1.val.g1 0)).length) :=
    (((const 2).mul bits).add (const 1)).of_le (fun i => (CurvePoint.point_len ..).le)
  simp only [BLSAggregateRecover.scale,scaleW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem unpack : Controlled size (fun _ b => BLSPrivateLookup.unpack b) := by
  intro b hb
  simp only [BLSPrivateLookup.unpack,route,BLSPrivateLookup.flatten,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem uniform : ∃ K d : ℕ,∀ G B,(machine G B).M.cost ≤ K*(size (G,B)+1)^d := by
  have hscale : Controlled size (fun i b => scaled i.1 b) := by
    intro b hb
    exact GQCost.sqStage (a:=fun i : Args => BLSAggregateRecover.scale i.1 (b i))
      (b:=fun i : Args => BLSAggregateRecover.scalar i.1) (scale b hb) fieldCurve
  have cu : Controlled size (fun i _ => BLSAggregateRecover.scalar i.1) := fun _ _ => fieldCurve
  have inv : Controlled size (fun i _ => BLSAggregateInverse.machine (width i.1) i.1.val.q) := fun _ _ => inverse
  have hu : Controlled size (fun i b => unmask i.1 b) := chainP subtract (chainP (firstP cu) hscale)
  have h : Controlled size (fun i b => machine i.1 b) :=
    chainP openCount (chainP (firstP inv) (chainP unpack hu))
  obtain ⟨K,d,h⟩ := h Prod.snd (linear (by intro i;unfold size;omega))
  exact ⟨K,d,fun G B => (Stage.cost _).trans (h (G,B))⟩

end Foundations.BLSAggregateRecoverCost
