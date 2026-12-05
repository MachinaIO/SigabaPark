import Definitions.Def_Foundations_ThresholdBLSAccountLoss
import Definitions.Def_Foundations_ThresholdBLSDynamicStage

/-! Compare every first-stage outcome against the physical installer, retaining its actual behavior on malformed packets. -/
namespace Foundations.ThresholdBLSAccountLaunch
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity Probability.PMF
open ThresholdBLSAccountChoices ThresholdBLSDynamicStage
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)
variable (A : Adversary) (cap : Limits) (input : W) (t Q : ℕ)
noncomputable def installer := ThresholdBLSRosterRuntime.machine P cap.roster t A.select input
noncomputable def draw := ThresholdBLSRosterDraw.machine P cap.roster t A.select input

theorem fit {X R : Type} (D I E : Machine) (pk : W) (μ : PMF X) (ν : PMF R) (packet : X → R → W)
    (drawLaw : D.run pk=μ.bind (fun x => ν.map (packet x)))
    (installLaw : I.run pk=μ.bind (fun x => ν.bind (fun r => E.run (packet x r))))
    (x : X) (r : R) (hx : x∈μ.support) (hr : r∈ν.support) :
    (packet x r).length≤D.time ∧ ∀ st∈(E.run (packet x r)).support,st.length≤I.time := by
  constructor
  · apply MLoop.length_le_time_of_mem_run D pk
    rw [drawLaw]
    exact (PMF.mem_support_bind_iff ..).2 ⟨x,hx,(PMF.mem_support_map_iff ..).2 ⟨r,hr,rfl⟩⟩
  · intro st hs
    apply MLoop.length_le_time_of_mem_run I pk
    rw [installLaw]
    exact (PMF.mem_support_bind_iff ..).2 ⟨x,hx,(PMF.mem_support_bind_iff ..).2 ⟨r,hr,hs⟩⟩

def viewOf (c : Choice) (v : Fin c.n) (a : Fin c.n → F P) :=
  ThresholdBLSAccountSource.view P c (fun i => P.val.g2 (a i).val) (ThresholdBLSFraming.leak P v a)

theorem installed {raw : W} (k : F P) (r : Fin cap.roster → F P) (B : ℕ)
    (packetFit : (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 k.val) r]).length≤B)
    (c : Choice) (hc : parse cap raw=some c) (v : Fin c.n) (hv : ThresholdBLSAccountSource.victim c=some v)
    (hn : c.n≤cap.roster) :
    let keys := ThresholdBLSRosterView.keys P c v hn k r
    (ThresholdBLSRosterRuntime.install P cap.roster B).M.run (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 k.val) r])=
      PMF.pure (ThresholdBLSAccountWin.record P keys v (viewOf P c v keys)) := by
  intro keys
  obtain ⟨eq,_,_,size⟩ := parsed cap raw c hc
  refine Eq.trans ?_ (congrArg PMF.pure (ThresholdBLSRosterView.record_eq P c v hn k r size hv))
  rw [←eq]
  exact ThresholdBLSRosterRuntime.install_run P cap.roster B c _ r (ThresholdBLSTwistPorts.point_len ..) (size ▸ hn)
    (by rw [eq];exact packetFit)

theorem compareLaw (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (raw : W) (r : Fin cap.roster → F P)
    (I : Machine) (μ : PMF W) (stateFit : ∀ st∈μ.support,st.length≤I.time)
    (yes : ∀ c,parse cap raw=some c → ∀ v,ThresholdBLSAccountSource.victim c=some v → ∀ hn : c.n≤cap.roster,
      let keys := ThresholdBLSRosterView.keys P c v hn (field P k) r
      μ=PMF.pure (ThresholdBLSAccountWin.record P keys v (viewOf P c v keys))) :
    prob (trial P code A cap raw k H Q r) (·=true) ≤ prob
      (μ.bind (process P code I (finish P cap.roster I A.attack) A.attack (field P k) (field P ∘ H) Q)) (BLSMarking.eligible Q) := by
  have lose (d : PMF (BLSMarking.Transcript M)) : prob (PMF.pure false) (·=true) ≤ prob d (BLSMarking.eligible Q) := by
    simp [prob,ENNReal.toReal_nonneg]
  cases hc : parse cap raw with
  | none => simpa only [trial,hc] using lose _
  | some c =>
    cases hv : ThresholdBLSAccountSource.victim c with
    | none => simpa only [trial,hc,hv] using lose _
    | some v =>
      have hn := (parsed cap raw c hc).2.1
      let keys := ThresholdBLSRosterView.keys P c v hn (field P k) r
      let view := viewOf P c v keys
      let st := ThresholdBLSAccountWin.record P keys v view
      have key : keys v=field P k := by simp [keys,ThresholdBLSRosterView.keys]
      have hst : μ=PMF.pure st := yes c hc v hv hn
      have len := stateFit st (by rw [hst];simp)
      rw [hst,PMF.pure_bind]
      have h := good P code hn I A.attack keys v c.d view (field P ∘ H) Q len
      simp only [trial,hc,hv,dif_pos hn,play]
      exact h.trans_eq (congrArg (fun k => prob (process P code I (finish P cap.roster I A.attack) A.attack k (field P ∘ H) Q st) (BLSMarking.eligible Q)) key)

theorem compare (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P)
    (raw : W) (r : Fin cap.roster → F P) (I : Machine) (B : ℕ)
    (packetFit : (encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r]).length≤B)
    (stateFit : ∀ st∈((ThresholdBLSRosterRuntime.install P cap.roster B).M.run (encodeTuple
      [raw,ThresholdBLSRosterDraw.draw P cap.roster (P.val.g2 (field P k).val) r])).support,st.length≤I.time) :
    let a := field P k
    let pk := P.val.g2 a.val
    let packet := encodeTuple [raw,ThresholdBLSRosterDraw.draw P cap.roster pk r]
    let E := finish P cap.roster I A.attack
    prob (trial P code A cap raw k H Q r) (·=true) ≤ prob
      (((ThresholdBLSRosterRuntime.install P cap.roster B).M.run packet).bind (process P code I E A.attack a (field P ∘ H) Q))
      (BLSMarking.eligible Q) := by
  exact compareLaw P code A cap Q k H raw r I _ stateFit (installed P cap _ r B packetFit)

end Foundations.ThresholdBLSAccountLaunch
