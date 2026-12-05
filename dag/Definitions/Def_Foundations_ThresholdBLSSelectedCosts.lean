import Definitions.Def_Foundations_ThresholdBLSSelectedArithmetic

/-! Uniform bounds for the sampler, G2 commitments, compact encoding and G1/G2 scalar inputs
used by the runtime-selected installer. -/
namespace Foundations.ThresholdBLSSelectedCosts
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing MerkleBounds GQCost ShamirRoot
open RSAHashStages RSAHashWires ThresholdBLSBudgetRules ThresholdBLSRowTape ThresholdBLSTwistPorts
open ThresholdBLSLinear Cslib.Crypto.Protocols.SecretSharing
variable {ι : Type} {z : ι → ℕ}
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
variable (P : ι → Certified.Params) (n d t : ι → ℕ)

theorem sample (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hd : Poly z d) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSMaskTape.machine (P i) (t i) (d i) (ThresholdBLSSetupMatrix.resize (P i) (d i)).M).cost) := by
  have hk := kPoly P hp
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
      apply ThresholdBLSSetupBudget.concat
      intro j
      simp [ThresholdBLSSetupMatrix.wide,ThresholdBLSMaskWords.extract,width]
      rfl
  have post := actual (s:=fun i => ThresholdBLSSetupMatrix.resize (P i) (d i)) resize
  obtain ⟨a,b,h⟩ := ThresholdBLSMaskTape.uniform_binary
  exact ((MerkleBounds.const a).mul (((((hk.add ht).add hd).add post).add (MerkleBounds.const 1)).pow b)).of_le
    (fun i => h ⟨P i,t i,d i,_⟩)

theorem commit (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) : Poly z (fun i => (ThresholdBLSRuntimeCommit.machine (P i) (n i)).bound) := by
  have hg := g2WidthP P hp
  have hk := kPoly P hp
  have hw : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  have r := batch P n _ _ hk hn hg (rows2 P hp)
  apply sv _ _ _ _ _ r
  · simp [ThresholdBLSRuntimeCommit.layout,bytes];polycost
  · let ls := fun i => ThresholdBLSRuntimeCommit.layout (P i) (n i)
    have compact := (hn.mul hk).of_le (fun i => ThresholdBLSSetupBudget.concat (bytes (ls i)) (ls i)
      (fun j : Fin (n i) => ThresholdBLSSetupTape.compactOne (P i) j) (k (P i)) (fun _ => Nat.min_le_left ..))
    simp [ls,ThresholdBLSRuntimeCommit.layout,bytes] at compact
    simp [ThresholdBLSRuntimeCommit.layout,ThresholdBLSRuntimeCommit.args,ThresholdBLSSetupTape.compact,
      bytes,width,tuple,point_len]
    polycost

theorem compact (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) : Poly z (fun i => (ThresholdBLSShamirFinalize.compact (P i) (n i)).bound) := by
  have hk := kPoly P hp
  have hg := g2WidthP P hp
  have hw : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  let L := fun i => ThresholdBLSShamirFinalize.layout (P i) (n i)
  have flat := (hn.mul hk).of_le (fun i => ThresholdBLSSetupBudget.concat (bytes (L i)) (L i)
    (fun j : Fin (n i) => ThresholdBLSInstallTape.chunk (P i) j) (k (P i)) (fun _ => Nat.min_le_left ..))
  have framed := (hn.mul (((MerkleBounds.const 2).mul hk).add (MerkleBounds.const 1))).of_le (fun i =>
    ThresholdBLSRosterBudget.tupleBound (bytes (L i)) (L i) (fun j : Fin (n i) => ThresholdBLSInstallTape.chunk (P i) j) (k (P i)) (fun _ => Nat.min_le_left ..))
  simp [L,ThresholdBLSShamirFinalize.layout,ThresholdBLSInstallTape.layout,bytes] at flat framed
  apply rt <;> simp [ThresholdBLSShamirFinalize.layout,ThresholdBLSInstallTape.layout,ThresholdBLSShamirFinalize.expr,bytes,width,RSAHashWires.tuple] <;> polycost
theorem widthP (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) : Poly z (fun i => CurveField.W (P i).val.q) := by
  have hk := kPoly P hp
  exact (hk.of_le (fun i => Nat.size_le.2 (Nat.lt_log2_self (n:=(P i).val.q)))).add (MerkleBounds.const 1)
theorem narrow (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) : Poly z (fun i => (ThresholdBLSGroupSlopes.finish (P i) (n i)).bound) := by
  apply wire ((widthP P hp).mul hn)
  apply (hn.mul (kPoly P hp)).of_le
  intro i
  apply ThresholdBLSSetupBudget.concat
  intro j;exact Nat.min_le_left ..
end Foundations.ThresholdBLSSelectedCosts
