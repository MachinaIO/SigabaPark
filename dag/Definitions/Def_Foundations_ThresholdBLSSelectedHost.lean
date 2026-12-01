import Definitions.Def_Foundations_ThresholdBLSRosterHandler
import Definitions.Def_Foundations_ThresholdBLSAccountEndpoint

/-! The same compiled adaptive host executes the transcript of every source-selected grouped
roster, including malformed requests and quota exhaustion. -/
namespace Foundations.ThresholdBLSSelectedHost
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSOracle
open ThresholdBLSChoiceKernel (Inputs)
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSRosterHandler (procs privateRecord)
open ThresholdBLSInstalled (bound)
variable (i : Inputs)
noncomputable def machine (I : Machine) (A : Machine 2) :=
  ThresholdBLSPairedHost.machine (ThresholdBLSPrivateMachine.machine I (procs i (bound i.P I)) A
    (pointSize i.P) (ThresholdBLSLocal.cap i.P)) (g1Width i.P)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
noncomputable def process (I : Machine) (A : Machine 2) (a : F i.P) (H : M → F i.P) (Q : ℕ) (p : W) :=
  A.runWith (ThresholdGSPrivatePorts.respond (procs i (bound i.P I)) (ThresholdBLSLocal.cap i.P)
    (ThresholdBLSPairedHost.host (BLSForgery.handler i.P code Q (scalar i.P a) (scalar i.P ∘ H)) (g1Width i.P)) p)
    (ThresholdBLSViewPort.result I.time [] p) []
theorem launch (I : Machine) (A : Machine 2) (a : F i.P) (H : M → F i.P) (Q : ℕ) :
    (machine i I A).runWith (BLSForgery.handler i.P code Q (scalar i.P a) (scalar i.P ∘ H)) (i.P.val.g2 a.val) []=
      (I.run (i.P.val.g2 a.val)).bind (process i code I A a H Q) := by
  have width : (i.P.val.g2 a.val).length=pointSize i.P := point_len ..
  rw [machine,ThresholdBLSPairedHost.run,ThresholdBLSPrivateMachine.run _ _ _ _ _ _ _ width];rfl

theorem transcript {n : ℕ} (counts : Fin n → ℕ) {V : Type} [AddCommGroup V] [Module (F i.P) V] [Fintype V]
    (mat : ThresholdBLSSelection.Row counts → ThresholdSpanSharing.Form (F i.P) V) (I : Machine) (A : Machine 2)
    (a : F i.P) (H : M → F i.P) (Q : ℕ) (u r : V) (v : W) (hn : n ≤ i.owners)
    (hr : (ThresholdBLSGroupReply.order counts).length ≤ i.rows) (fit : (privateRecord i counts mat u r v).length ≤ I.time) :
    process i code I A a H Q (privateRecord i counts mat u r v)=
      A.runWith (real i.P code (ThresholdBLSSelection.grouped counts) (fun j => mat j (a,r+a • u)) H Q) v [] := by
  let c := PrimeShamirTapeSchemes.pack (k i.P) (ThresholdBLSEmbedding.slope i.P (ThresholdBLSRosterHandler.capped i counts mat) u)
  let b := PrimeShamirTapeSchemes.pack (k i.P) (ThresholdBLSEmbedding.offset i.P (ThresholdBLSRosterHandler.capped i counts mat) r)
  let header := encodeTuple [c,ThresholdBLSRosterHandler.schedule counts]
  have short (x) (mem : x∈[header,b,v]) : List.length x≤I.time := (Cascade.PacketRoute.field_len _ _ mem).trans fit
  have view := ThresholdBLSViewPort.decode I.time [] header b v (short header (by simp)) (short b (by simp)) (short v (by simp))
  unfold process
  rw [show ThresholdBLSViewPort.result I.time [] (privateRecord i counts mat u r v)=v from view]
  apply congrArg (fun oracle => A.runWith oracle v [])
  funext z log
  exact ThresholdBLSRosterHandler.handler i counts mat code u r a H hn hr Q _ v (by unfold bound;omega)
    (fit.trans (by unfold bound;omega)) z log
open MerkleBounds ThresholdBLSBudgetRules
theorem budget {ι : Type} {z : ι → ℕ} (p : ι → Inputs) (I : ι → Machine) (A : ι → Machine 2)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (p i).P)) (hn : Poly z (fun i => (p i).owners))
    (hr : Poly z (fun i => (p i).rows)) (hi : Poly z (fun i => (I i).cost)) (ha : Poly z (fun i => (A i).cost)) :
    Poly z (fun i => (machine (p i) (I i) (A i)).cost) := by
  let b := fun i => bound (p i).P (I i)
  have hb : Poly z b := (time hi).add (((MerkleBounds.const 4).mul (g1WidthP _ hp)).add (MerkleBounds.const 2))
  let B := fun i => 4*b i+2
  have hB : Poly z B := ((MerkleBounds.const 4).mul hb).add (MerkleBounds.const 2)
  exact ThresholdBLSHostBudget.host _ I A _ hi ha (actual (s:=fun i => ThresholdBLSScheduledReply.machine (p i) (B i))
    (ThresholdBLSScheduledReply.budget p B hp hn hr hB)) hp
end Foundations.ThresholdBLSSelectedHost
