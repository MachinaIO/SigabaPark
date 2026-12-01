import Definitions.Def_Foundations_ThresholdBLSBudgetRules
import Definitions.Def_Foundations_ThresholdBLSSetupTape

/-! Dimension and field-width bounds for the sampled setup matrix and G2 roster. -/
namespace Foundations.ThresholdBLSSetupBudget
open Cslib Turing SigabaNeo SigabaNeo.Tape.Prog Pairing ShamirRoot RSAHashStages RSAHashWires MerkleBounds GQCost
open ThresholdBLSBudgetRules ThresholdBLSRowTape ThresholdBLSLinear
variable {ι : Type} {z : ι → ℕ}
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)

theorem concat {n : ℕ} (len : ℕ) (ks : List ℕ) (f : Fin n → Expr) (b : ℕ) (h : ∀ j,width len ks (f j)≤b) :
    width len ks (ThresholdBLSMaskWords.concat (List.ofFn f))≤n*b := by
  induction n with
  | zero => simp [ThresholdBLSMaskWords.concat,width]
  | succ n ih =>
    rw [List.ofFn_succ,ThresholdBLSMaskWords.concat,width,Nat.succ_mul]
    exact (Nat.add_le_add (h 0) (ih (fun j => f j.succ) (fun j => h j.succ))).trans_eq (Nat.add_comm ..)

variable (P : ι → Certified.Params) (d n t : ι → ℕ)
theorem matrix (M : ∀ i,ThresholdBLSSetupMatrix.Matrix (P i) (N:=n i) (d:=d i))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hd : Poly z d) (hn : Poly z n) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSSetupMatrix.machine (P i) (M i) (t i)).cost) := by
  have hk := kPoly P hp
  have hb : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  have hmask : Poly z (fun i => ThresholdBLSMaskTape.width (P i)) := hk
  have hhead : Poly z (fun i => (ThresholdBLSMaskTape.header (P i)).length) := by
    apply (((MerkleBounds.const 4).mul hk).add (MerkleBounds.const 9)).of_le
    intro i
    have h := ThresholdBLSMaskTape.header_length (P i)
    rw [MultiTapeTM.length_frame] at h
    change (ThresholdBLSMaskTape.header (P i)).length ≤ 4*ThresholdBLSMaskTape.width (P i)+9
    omega
  have resize : Poly z (fun i => (ThresholdBLSSetupMatrix.resize (P i) (d i)).bound) := by
    apply rt
    · simp [ThresholdBLSMaskWords.sizes,bytes]
      polycost
    · apply (hd.mul (hk.add (MerkleBounds.const 1))).of_le
      intro i
      apply concat
      intro j
      simp [ThresholdBLSSetupMatrix.wide,ThresholdBLSMaskWords.extract,width]
      rfl
  have dots : Poly z (fun i => (ThresholdGSFlatVector.dots (ThresholdBLSSetupMatrix.wordWidth (P i)) (M i)).bound) := by
    unfold ThresholdGSFlatVector.dots PrimeShamirTape.work PrimeShamirTape.lineCost SubsetSumVerifyTape.scanCount
    dsimp only
    polycost
  have post := GenericThresholdSig.KeyGenTape.seqCost
    (actual (s:=fun i => ThresholdBLSSetupMatrix.resize (P i) (d i)) resize)
    (actual (s:=fun i => ThresholdGSFlatVector.dots (ThresholdBLSSetupMatrix.wordWidth (P i)) (M i)) dots)
  obtain ⟨a,b,h⟩ := ThresholdBLSMaskTape.uniform_binary
  exact ((MerkleBounds.const a).mul (((((hk.add ht).add hd).add post).add (MerkleBounds.const 1)).pow b)).of_le
    (fun i => h ⟨P i,t i,d i,_⟩)

theorem setup (M : ∀ i,ThresholdBLSSetupMatrix.Matrix (P i) (N:=n i) (d:=d i))
    (c : ∀ i, Fin (n i) → F (P i))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hd : Poly z d) (hn : Poly z n) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSSetupTape.machine (P i) (M i) (c i) (t i)).cost) := by
  have hk := kPoly P hp
  have hb : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  have hg := g2WidthP P hp
  have rows := batch P n (fun i => ThresholdBLSTwistPorts.pointSize (P i)) (fun i => (g2 (P i)).M)
    hk hn hg (rows2 P hp)
  have cap : Poly z (fun i => ThresholdBLSSetupTape.cap (P i)) := by
    simp [ThresholdBLSSetupTape.cap,bytes]
    polycost
  have pre : Poly z (fun i => (route [ThresholdBLSTwistPorts.pointSize (P i)] (tuple [.literal [],.reg 0])).bound) := by
    apply rt <;> simp [bytes,width,tuple] <;> polycost
  have compact : ∀ i len ks,width len ks (ThresholdBLSSetupTape.compact (P i) (N:=n i))≤n i*k (P i) := by
    intro i len ks
    apply concat
    intro j
    exact Nat.min_le_left .. 
  unfold ThresholdBLSSetupTape.machine ThresholdBLSSetupTape.pipeline
  apply GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost
    (actual (s:=fun i => route [ThresholdBLSTwistPorts.pointSize (P i)] (tuple [.literal [],.reg 0])) pre)
    (GenericThresholdDec.UniformCost.carry (matrix P d n t M hp hd hn ht) cap))
  apply Poly.of_le _ (fun _ => Stage.cost _)
  apply sv _ _ _ _ _ rows
  · simp [bytes]
    polycost
  · simp [ThresholdBLSSetupTape.routeArgs,tuple,width,PrimeShamirTapeSchemes.pack_length,ThresholdBLSTwistPorts.point_len,bytes]
    have hc := (hn.mul hk).of_le (fun i => compact i (bytes [ThresholdBLSSetupMatrix.wordWidth (P i)*n i,ThresholdBLSTwistPorts.pointSize (P i)]) [ThresholdBLSSetupMatrix.wordWidth (P i)*n i,ThresholdBLSTwistPorts.pointSize (P i)])
    simp [bytes] at hc
    polycost
end Foundations.ThresholdBLSSetupBudget
