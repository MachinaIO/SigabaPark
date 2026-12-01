import Definitions.Def_Foundations_ThresholdBLSAccountLaunch

/-! The accountable two-stage source game reduces to one ordinary BLS forgery machine for every runtime coalition and victim, with the bounded fair-sampling factor. -/
namespace Foundations.ThresholdBLSAccountEndpoint
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity Probability.PMF
open ThresholdBLSAccountChoices ThresholdBLSDynamicStage ThresholdBLSAccountLaunch
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
variable (A : Adversary) (cap : Limits) (input : W) (t Q : ℕ)
noncomputable def reduction := machine P cap.roster (ThresholdBLSRosterRuntime.machine P cap.roster t A.select input) A.attack

theorem joint {X R Y Z : Type} (D I E : Machine) (pk : W) (μ : PMF X) (ν : PMF R)
    (packet : X → R → W) (source : X → R → PMF Y) (process : W → PMF Z) (p : Y → Prop) (q : Z → Prop)
    (drawLaw : D.run pk=μ.bind (fun x => ν.map (packet x)))
    (initLaw : I.run pk=μ.bind (fun x => ν.bind (fun r => E.run (packet x r))))
    (branch : ∀ x r,(packet x r).length≤D.time → (∀ st∈(E.run (packet x r)).support,st.length≤I.time) →
      prob (source x r) p≤prob ((E.run (packet x r)).bind process) q) :
    prob (μ.bind (fun x => ν.bind (source x))) p≤prob ((I.run pk).bind process) q := by
  rw [initLaw,PMF.bind_bind]
  apply ThresholdBLSEvent.bind_mono
  intro raw hr
  rw [PMF.bind_bind]
  apply ThresholdBLSEvent.bind_mono
  intro r hs
  have facts := ThresholdBLSAccountLaunch.fit D I E pk μ ν packet drawLaw initLaw raw r hr hs
  exact branch raw r facts.1 facts.2

theorem transferWith (I D F : Machine) (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P)
    (drawLaw : D.run (P.val.g2 (field P k).val)=(A.select.run input).bind (fun raw => (ThresholdBLSCoins.vector P t).map
      (fun r => encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r])))
    (initLaw : I.run (P.val.g2 (field P k).val)=(A.select.run input).bind (fun raw => (ThresholdBLSCoins.vector P t).bind
      (fun r => F.run
        (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r]))))
    (valid : ∀ raw r,(encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r]).length≤D.time →
      ∀ c,parse cap raw=some c → ∀ v,ThresholdBLSAccountSource.victim c=some v → ∀ hn : c.n≤cap.roster,
      let keys := ThresholdBLSRosterView.keys P c v hn (field P k) r
      F.run (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r])=
        PMF.pure (ThresholdBLSAccountWin.record P keys v (ThresholdBLSAccountLaunch.viewOf P c v keys))) :
    prob ((A.select.run input).bind fun raw => (ThresholdBLSCoins.vector P t).bind (trial P code A cap raw k H Q)) (·=true) ≤
    prob ((I.run (P.val.g2 (field P k).val)).bind (process P code I (finish P cap.roster I A.attack) A.attack (field P k) (field P ∘ H) Q))
      (BLSMarking.eligible Q) := by
  exact joint D I F (P.val.g2 (field P k).val)
    (A.select.run input) (ThresholdBLSCoins.vector P t)
    (fun raw r => encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r])
    (fun raw r => trial P code A cap raw k H Q r) (process P code I (finish P cap.roster I A.attack) A.attack (field P k) (field P ∘ H) Q)
    (·=true) (BLSMarking.eligible Q) drawLaw initLaw
    (fun raw r fit hs => ThresholdBLSAccountLaunch.compareLaw P code A cap Q k H raw r I _ hs (valid raw r fit))

theorem transfer (I D : Machine) (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P)
    (drawLaw : D.run (P.val.g2 (field P k).val)=(A.select.run input).bind (fun raw => (ThresholdBLSCoins.vector P t).map
      (fun r => encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r])))
    (initLaw : I.run (P.val.g2 (field P k).val)=(A.select.run input).bind (fun raw => (ThresholdBLSCoins.vector P t).bind
      (fun r => (ThresholdBLSRosterRuntime.install P cap.roster D.time).M.run
        (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r])))) :
    prob ((A.select.run input).bind fun raw => (ThresholdBLSCoins.vector P t).bind (trial P code A cap raw k H Q)) (·=true) ≤
    prob ((I.run (P.val.g2 (field P k).val)).bind (process P code I (finish P cap.roster I A.attack) A.attack (field P k) (field P ∘ H) Q))
      (BLSMarking.eligible Q) := by
  exact transferWith P code A cap input t Q I D (ThresholdBLSRosterRuntime.install P cap.roster D.time).M
    k H drawLaw initLaw (fun raw r fit => ThresholdBLSAccountLaunch.installed P cap (field P k) r D.time fit)

theorem introduced (I D : Machine)
    (drawLaw : ∀ a : F P,D.run (P.val.g2 a.val)=(A.select.run input).bind (fun raw => (ThresholdBLSCoins.vector P t).map
      (fun r => encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 a.val) r])))
    (initLaw : ∀ a : F P,I.run (P.val.g2 a.val)=(A.select.run input).bind (fun raw => (ThresholdBLSCoins.vector P t).bind
      (fun r => (ThresholdBLSRosterRuntime.install P cap.roster D.time).M.run
        (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 a.val) r])))) : ThresholdBLSCoins.survival t ^ cap.roster *
    prob (ThresholdBLSAccountSource.experiment P code A cap input Q) (·=true) ≤
    prob (BLSForgery.experiment P code Q (machine P cap.roster I A.attack)) (BLSMarking.eligible Q) := by
  apply (ThresholdBLSAccountLoss.loss P code A cap input Q t).trans
  apply ThresholdBLSEvent.bind_mono (BLSGroupROM.uniformScalar P)
  intro k _
  apply ThresholdBLSEvent.bind_mono (pi (fun _ : M => BLSGroupROM.uniformScalar P))
  intro H _
  let a := field P k
  let E := finish P cap.roster I A.attack
  let f := fun z : W × List M => BLSForgery.finish P code k H z.1 z.2
  let run := (machine P cap.roster I A.attack).runWith (BLSForgery.handler P code Q k H) (P.val.g2 k.val) []
  change _ ≤ prob (run.bind (fun z => PMF.pure (f z))) _
  rw [show run.bind (fun z => PMF.pure (f z))=run.map f from PMF.bind_pure_comp ..]
  have eq := law P code cap.roster I A.attack a (field P ∘ H) Q
  have hk : ThresholdBLSLinear.scalar P a=k := scalar_field P k
  have hv : a.val=k.val := congrArg Fin.val hk
  have hh : ThresholdBLSLinear.scalar P ∘ (field P ∘ H)=H := funext fun m => scalar_field P (H m)
  rw [hk,hv,hh] at eq
  rw [show run.map f=_ from eq]
  rw [←hv]
  exact transfer P code A cap input t Q I D k H (drawLaw a) (initLaw a)

theorem bound : ThresholdBLSCoins.survival t ^ cap.roster *
    prob (ThresholdBLSAccountSource.experiment P code A cap input Q) (·=true) ≤
    prob (BLSForgery.experiment P code Q (reduction P A cap input t)) (BLSMarking.eligible Q) := by
  exact introduced P code A cap input t Q (ThresholdBLSRosterRuntime.machine P cap.roster t A.select input)
    (ThresholdBLSRosterDraw.machine P cap.roster t A.select input)
    (ThresholdBLSRosterDraw.law P cap.roster t A.select input)
    (ThresholdBLSRosterRuntime.game P cap.roster t A.select input)

end Foundations.ThresholdBLSAccountEndpoint
