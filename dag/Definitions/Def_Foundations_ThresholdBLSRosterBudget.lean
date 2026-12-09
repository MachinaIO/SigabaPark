import Definitions.Def_Foundations_ThresholdBLSSetupBudget
import Definitions.Def_Foundations_ThresholdBLSRosterRuntime

/-! Uniform bit-width cost of sampling, selecting and installing one runtime accountable roster. -/
namespace Foundations.ThresholdBLSRosterBudget
open SigabaNeo Cslib Turing Pairing MerkleBounds GQCost ShamirRoot ThresholdBLSBudgetRules
open ThresholdBLSRowTape ThresholdBLSTwistPorts RSAHashStages RSAHashWires
variable {ι : Type} {z : ι → ℕ}
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem tupleBound {n : ℕ} (L : ℕ) (ks : List ℕ) (f : Fin n → Expr) (w : ℕ)
    (h : ∀ j,width L ks (f j)≤w) : width L ks (tuple (List.ofFn f))≤n*(2*w+1) := by
  induction n with
  | zero => simp [tuple,width]
  | succ n ih =>
    rw [List.ofFn_succ]
    change 2*width L ks (f 0)+1+width L ks (tuple (List.ofFn fun j => f j.succ)) ≤ (n+1)*(2*w+1)
    rw [Nat.add_mul,one_mul]
    have hh := h 0
    have tt := ih (fun j => f j.succ) (fun j => h j.succ)
    omega

variable (P : ι → Certified.Params) (n t : ι → ℕ) (A : ι → Machine) (x : ι → List Bool)
theorem draw (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (ht : Poly z t)
    (hA : Poly z (fun i => (A i).cost)) (hx : Poly z (fun i => (x i).length)) :
    Poly z (fun i => (ThresholdBLSRosterDraw.machine (P i) (n i) (t i) (A i) (x i)).cost) := by
  have hk := kPoly P hp
  have hb : Poly z (fun i => ThresholdBLSSetupMatrix.wordWidth (P i)) := hk.add (MerkleBounds.const 1)
  have hg := g2WidthP P hp
  have roster : Poly z (fun i => (ThresholdBLSRosterSample.roster (P i) (n i) (t i)).cost) := by
    unfold ThresholdBLSRosterSample.roster
    apply GenericThresholdSig.KeyGenTape.seqCost _ (ThresholdBLSSetupBudget.setup P n n t _ _ hp hn hn ht)
    apply Poly.of_le _ (fun _ => Stage.cost _)
    exact wire hg (((MerkleBounds.const 2).mul hg).add (MerkleBounds.const 1))
  let L := fun i => ThresholdBLSInstallTape.layout (P i) (n i)
  have hL : Poly z (fun i => bytes (L i)) := by simp [L,ThresholdBLSInstallTape.layout,bytes]; polycost
  have expand : Poly z (fun i => (ThresholdBLSRosterDraw.expand (P i) (n i)).bound) := by
    unfold ThresholdBLSRosterDraw.expand
    apply rt _ _ hL
    have inner := (hn.mul (((MerkleBounds.const 2).mul hk).add (MerkleBounds.const 1))).of_le
      (fun i => tupleBound (bytes (L i)) (L i) (fun j : Fin (n i) => ThresholdBLSInstallTape.chunk (P i) j)
        (k (P i)) (fun _ => Nat.min_le_left ..))
    simp [L,ThresholdBLSRosterDraw.writer,tuple,width,ThresholdBLSInstallTape.layout,bytes]
    simp [L,ThresholdBLSInstallTape.layout,bytes] at inner
    polycost
  have hcap : Poly z (fun i => bytes (ThresholdBLSRosterDraw.layout (P i) (n i))) := by
    simp [ThresholdBLSRosterDraw.layout,ThresholdBLSInstallTape.layout,bytes];polycost
  unfold ThresholdBLSRosterDraw.machine
  apply GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost roster
    (actual (s:=fun i => ThresholdBLSRosterDraw.expand (P i) (n i)) expand))
  apply Poly.of_le _ (fun _ => Stage.cost _)
  unfold ThresholdBLSSelectTape.machine
  let len := fun i => bytes (ThresholdBLSRosterDraw.layout (P i) (n i))
  have hwrite : Poly z (fun i => width (len i) [] (ThresholdBLSSelectTape.arg (x i))) := by
    simp [ThresholdBLSSelectTape.arg,tuple,width]
    change Poly z (fun i => 2*(x i).length+1+(2*len i+1+0))
    polycost
  have hspace : Poly z (fun i => ThresholdBLSSelectTape.capacity (x i) (len i)) := by
    simp [ThresholdBLSSelectTape.capacity,bytes]
    polycost
  exact sqStage (wire hcap hwrite) (GQExtractCost.carry (a:=fun i => ⟨A i,(A i).cost,le_rfl⟩) hspace hA)

open ThresholdBLSRosterRoutes Yao.PrepWriter Cascade.PacketRoute
local macro "route_cost" : tactic => `(tactic|
  (simp [Cascade.PacketRoute.route,Yao.PrepWriter.tuple,Yao.PrepWriter.cat,Yao.PrepWriter.framed,lit,Cascade.PacketRoute.field,slice]
   polycost))
theorem update (w : ι → ℕ) (hn : Poly z n) (hw : Poly z w) :
    Poly z (fun i => (ThresholdBLSRosterInstall.update (n i) (w i)).bound) := by
  unfold ThresholdBLSRosterInstall.update ThresholdBLSVictimPrefix.cap
  dsimp only
  polycost
theorem install (b : ι → ℕ) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSRosterRuntime.install (P i) (n i) (b i)).bound) := by
  have hk := kPoly P hp
  have hg := g2WidthP P hp
  have hw : Poly z (fun i => (ThresholdBLSRosterRuntime.zeroWide (P i)).length) := by
    simp [ThresholdBLSRosterRuntime.zeroWide,SigabaNeo.Lattices.Algo.length_toBits]
    exact hk.add (MerkleBounds.const 1)
  have hnr : Poly z (fun i => (ThresholdBLSRosterRuntime.zeroNarrow (P i)).length) := by
    simp [ThresholdBLSRosterRuntime.zeroNarrow,enc_len,bytes,ThresholdBLSRowTape.bits,SigabaNeo.Lattices.Algo.length_toBits]
    polycost
  unfold ThresholdBLSRosterRuntime.install ThresholdBLSRosterInstall.machine
  apply series
  · unfold ThresholdBLSRosterRoutes.unpack unpackW
    route_cost
  intro L hL
  apply series
  · unfold ThresholdBLSRosterRoutes.select selectW
    route_cost
  intro M hM
  apply ThresholdBLSBudgetRules.carry
  · unfold pub pubW
    route_cost
  · intro X hX
    exact update n _ hn (((MerkleBounds.const 2).mul hg).add (MerkleBounds.const 1))
  intro U hU
  apply ThresholdBLSBudgetRules.carry
  · unfold wide wideW
    route_cost
  · intro X hX
    exact update n _ hn hw
  intro V hV
  apply ThresholdBLSBudgetRules.carry
  · unfold narrow narrowW
    route_cost
  · intro X hX
    exact update n _ hn hnr
  intro X hX
  unfold finish finishW
  route_cost
theorem runtime (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (ht : Poly z t)
    (hA : Poly z (fun i => (A i).cost)) (hx : Poly z (fun i => (x i).length)) :
    Poly z (fun i => (ThresholdBLSRosterRuntime.machine (P i) (n i) (t i) (A i) (x i)).cost) := by
  have hd := draw P n t A x hp hn ht hA hx
  exact GenericThresholdSig.KeyGenTape.seqCost hd (actual (s:=fun i => ThresholdBLSRosterRuntime.install (P i) (n i) _)
    (install P n _ hp hn (ThresholdBLSBudgetRules.time hd)))
end Foundations.ThresholdBLSRosterBudget
