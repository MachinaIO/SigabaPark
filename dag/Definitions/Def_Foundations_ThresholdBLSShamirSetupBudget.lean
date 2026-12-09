import Definitions.Def_Foundations_ThresholdBLSSetupBudget
import Definitions.Def_Foundations_ThresholdBLSRosterBudget
import Definitions.Def_Foundations_ThresholdBLSShamirInstall
import Definitions.Def_Foundations_ThresholdBLSProductCost

/-! Uniform width cost of an entire Shamir installation for every dimension and runtime coalition bitmap. -/
namespace Foundations.ThresholdBLSShamirSetupBudget
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing MerkleBounds GQCost ShamirRoot
open RSAHashStages RSAHashWires ThresholdBLSBudgetRules ThresholdBLSRowTape ThresholdBLSTwistPorts
open ThresholdBLSLinear Cslib.Crypto.Protocols.SecretSharing
variable {ι : Type} {z : ι → ℕ}
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
variable (P : ι → Certified.Params) (n d t : ι → ℕ)

theorem runtime (M : ∀ i,Fin (n i) → ThresholdSpanSharing.Form (F (P i)) (Fin (d i) → F (P i)))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hd : Poly z d) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSRuntimeSetup.machine (P i) (M i) (t i)).cost) := by
  have hg := g2WidthP P hp
  have hk := kPoly P hp
  have hw : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  have r := batch P n _ _ hk hn hg (rows2 P hp)
  have pre : Poly z (fun i => (ThresholdBLSRuntimeSetup.before (P i) (n i)).bound) := by
    apply rt <;> simp [ThresholdBLSRuntimeSetup.args,bytes,width] <;> polycost
  have cap : Poly z (fun i => ThresholdBLSRuntimeSetup.cap (P i) (n i)) := by
    simp [ThresholdBLSRuntimeSetup.cap,ThresholdBLSRuntimeSetup.args,bytes];polycost
  unfold ThresholdBLSRuntimeSetup.machine
  apply GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost
    (actual (s:=fun i => ThresholdBLSRuntimeSetup.before (P i) (n i)) pre)
    (GenericThresholdDec.UniformCost.carry (ThresholdBLSSetupBudget.matrix P d n t _ hp hd hn ht) cap))
  apply Poly.of_le _ (fun i => Stage.cost (ThresholdBLSRuntimeCommit.machine (P i) (n i)))
  apply sv _ _ _ _ _ r
  · simp [ThresholdBLSRuntimeCommit.layout,bytes];polycost
  · let ls := fun i => ThresholdBLSRuntimeCommit.layout (P i) (n i)
    have compact := (hn.mul hk).of_le (fun i => ThresholdBLSSetupBudget.concat (bytes (ls i)) (ls i)
      (fun j : Fin (n i) => ThresholdBLSSetupTape.compactOne (P i) j) (k (P i)) (fun _ => Nat.min_le_left ..))
    simp [ls,ThresholdBLSRuntimeCommit.layout,bytes] at compact
    simp [ThresholdBLSRuntimeCommit.layout,ThresholdBLSRuntimeCommit.args,ThresholdBLSSetupTape.compact,
      bytes,width,tuple,point_len]
    polycost

variable (p : ∀ i,Shamir.Params (F (P i)) (Fin (n i)))
theorem setup (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n)
    (hd : Poly z (fun i => (p i).threshold)) (ht : Poly z t) :
    Poly z (fun i => (ThresholdBLSShamirSetup.machine (P i) (p i) (t i)).cost) := by
  have hk := kPoly P hp
  have hw : Poly z (fun i => ThresholdBLSSlopePack.w (P i)) := hk.add (MerkleBounds.const 1)
  have hg := g2WidthP P hp
  obtain ⟨C,e,prod⟩ := ThresholdBLSProductCost.uniform
  have hm : Poly z (fun i => (ThresholdBLSProductMatrix.shamir (P i) (p i) (ThresholdBLSSlopePack.w (P i))).cost) := by
    apply ((MerkleBounds.const C).mul ((((hw.add hn).add hn).add (MerkleBounds.const 1)).pow e)).of_le
    intro i
    simpa only [ThresholdBLSProductMatrix.shamir,ThresholdBLSProductCost.size,List.length_ofFn] using prod
      ⟨(P i).val.q,inferInstance,n i,_,List.ofFn (ThresholdBLSShamirProduct.factor (P i) (p i))⟩
  have s : Poly z (fun i => (ThresholdBLSSlopePack.stage (P i) (n i)).bound) := by
    apply rt
    · simp [bytes];polycost
    · apply (hn.mul hk).of_le
      intro i;apply ThresholdBLSSetupBudget.concat;intro j;exact Nat.min_le_left ..
  have slopes := GenericThresholdSig.KeyGenTape.seqCost hm (actual (s:=fun i => ThresholdBLSSlopePack.stage (P i) (n i)) s)
  have saved : Poly z (fun i => (ThresholdBLSShamirSetup.slopes (P i) (p i)).bound) := by
    apply sv _ _ _ _ _ slopes <;> simp [bytes,width] <;> polycost
  have key : Poly z (fun i => (ThresholdBLSShamirSetup.key (P i) (n i)).bound) := by
    apply rt <;> simp [bytes,width,tuple] <;> polycost
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost
    (actual (s:=fun i => ThresholdBLSShamirSetup.slopes (P i) (p i)) saved)
    (actual (s:=fun i => ThresholdBLSShamirSetup.key (P i) (n i)) key)) (runtime P n _ t _ hp hn hd ht)

open ThresholdBLSShamirRoutes Yao.PrepWriter Cascade.PacketRoute
local macro "route_cost" : tactic => `(tactic|
  (simp [Cascade.PacketRoute.route,Yao.PrepWriter.tuple,Yao.PrepWriter.cat,Yao.PrepWriter.framed,lit,Cascade.PacketRoute.field,slice]
   polycost))
theorem install (b : ι → ℕ) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n)
    (hd : Poly z (fun i => (p i).threshold)) (ht : Poly z t) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSShamirInstall.machine (P i) (p i) (t i) (b i)).bound) := by
  have hk := kPoly P hp
  have hg := g2WidthP P hp
  have hw : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  have compact : Poly z (fun i => (ThresholdBLSShamirFinalize.compact (P i) (n i)).bound) := by
    let L := fun i => ThresholdBLSShamirFinalize.layout (P i) (n i)
    have flat := (hn.mul hk).of_le (fun i => ThresholdBLSSetupBudget.concat (bytes (L i)) (L i)
      (fun j : Fin (n i) => ThresholdBLSInstallTape.chunk (P i) j) (k (P i)) (fun _ => Nat.min_le_left ..))
    have framed := (hn.mul (((MerkleBounds.const 2).mul hk).add (MerkleBounds.const 1))).of_le (fun i =>
      ThresholdBLSRosterBudget.tupleBound (bytes (L i)) (L i) (fun j : Fin (n i) => ThresholdBLSInstallTape.chunk (P i) j) (k (P i)) (fun _ => Nat.min_le_left ..))
    simp [L,ThresholdBLSShamirFinalize.layout,ThresholdBLSInstallTape.layout,bytes] at flat framed
    apply rt <;> simp [ThresholdBLSShamirFinalize.layout,ThresholdBLSInstallTape.layout,ThresholdBLSShamirFinalize.expr,bytes,width,RSAHashWires.tuple] <;> polycost
  have filt : Poly z (fun i => (ThresholdBLSShamirFinalize.filter (P i) (n i)).bound) := by
    unfold ThresholdBLSShamirFinalize.filter ThresholdBLSDisclose.cap;dsimp only;polycost
  unfold ThresholdBLSShamirInstall.machine ThresholdBLSShamirFinalize.finish
  apply ThresholdBLSBudgetRules.carry
  · unfold prepare prepareW
    route_cost
  · intro X hX
    exact sqStage (setup P n t p hp hn hd ht) compact
  intro X hX
  apply series
  · unfold openDraw openDrawW
    route_cost
  intro L hL
  apply ThresholdBLSBudgetRules.carry
  · unfold disclose discloseW
    route_cost
  · intro _ _;exact filt
  intro U hU
  unfold ThresholdBLSShamirRoutes.install installW
  route_cost
end Foundations.ThresholdBLSShamirSetupBudget
