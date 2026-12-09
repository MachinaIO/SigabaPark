import Definitions.Def_Foundations_ThresholdGSCompleteCost
import Definitions.Def_Foundations_ThresholdGSNamespaceClock

/-! # Initializing the programmable threshold GS reducer
The setup machine samples the corrupt coalition once from its ordinary
public key. The private state contains the resulting verification vector,
corrupt evaluations and key alongside the programmable simulator's empty
table and query histories. The coefficient-rounding error is charged once. -/
set_option maxHeartbeats 3000000
namespace Foundations.ThresholdGSProgrammableSetup
open SigabaNeo Cslib ROM Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ThresholdGSInternalSetup
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

def start (view : ROM.Word) := encodeTuple [view,ThresholdGSProofStore.stateWord empty]
def wrapW (B : ℕ) := tuple [tuple [field B 1,field B 2,field B 3],lit (ThresholdGSProofStore.stateWord empty)]
noncomputable def wrap (B : ℕ) := route B [1,2,3] (wrapW B)
theorem wrap_run (B : ℕ) (v c pk : ROM.Word) (hi : (encodeTuple [v,c,pk]).length≤B) :
    (wrap B).M.run (encodeTuple [v,c,pk])=PMF.pure (start (encodeTuple [v,c,pk])) := by
  rw [wrap,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hi]
  have l (a) (ha : a∈[v,c,pk]) := (field_len _ _ ha).trans hi
  simp (config:={decide:=true}) [wrapW,start,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,lit,
    List.take_of_length_le (l v (by simp)),List.take_of_length_le (l c (by simp)),List.take_of_length_le (l pk (by simp))]

noncomputable def machine (w b t : ℕ) (g : (ZMod P)ˣ) :=
  (ThresholdGSInternalSetup.machine p L num w b t g).andThenLin (wrap (ThresholdGSCompleteTape.viewLen N m w b)).M

private theorem liftLaw {α : Type} (I W : Machine) (x : ROM.Word) (μ : PMF α)
    (packet : α → ROM.Word) (sample : I.run x=μ.map packet)
    (save : ∀ r,W.run (packet r)=PMF.pure (start (packet r))) :
    (I.andThenLin W).run x=μ.map (fun r => start (packet r)) := by
  rw [Machine.run_andThenLin,sample,PMF.bind_map,← PMF.bind_pure_comp]
  exact congrArg (PMF.bind _) (funext save)

theorem law (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g pk : (ZMod P)ˣ) (hg : g^q=1) :
    (machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk]) =
      (LinearSigma.draws q t p.threshold).map (fun r => start (initial p L num w b g pk (fun j => Shamir.share p r 0 j))) := by
  apply liftLaw _ _ _ _ _ (ThresholdGSInternalSetup.run p L num w b t hw hn hb g pk hg)
  intro r
  exact wrap_run _ _ _ _ (ThresholdGSCompleteTape.lengths p L num w b g pk (fun j => Shamir.share p r 0 j)).le

theorem adaptive {α : Type} (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g pk : (ZMod P)ˣ)
    (hg : g^q=1) (hL : L.card=p.threshold) (a : ZMod q) (K : ROM.Word → PMF α) :
    CloseTo (((machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk])).bind K)
      ((uniformOfFintype (Shamir.Randomness p)).bind (fun r => K (start (initial p L num w b g pk (fun j => Shamir.share p r a j)))))
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  have h := ThresholdGSSetupPrecision.close p L num w b t hw hn hb g pk hg hL a (K ∘ start)
  rw [law p L num w b t hw hn hb g pk hg,PMF.bind_map]
  simpa only [run p L num w b t hw hn hb g pk hg,PMF.bind_map,Function.comp_def] using h

end Foundations.ThresholdGSProgrammableSetup
