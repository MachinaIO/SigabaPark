import Definitions.Def_Foundations_EtM_OneTime
import Definitions.Def_Foundations_OneAssociatedSigningCost
import Definitions.Def_Foundations_OneAssociatedCCA

/-! Discharge the one-signature trials in the CCA game by concrete
adversaries against the capped one-time MAC forgery experiment. -/
set_option maxRecDepth 12000
namespace Foundations.OneAssociatedSigningTrial
open SigabaNeo Cslib Turing OneAssociatedGame OneAssociatedSemantic
open RejectionGuess (avg)
open OneAssociatedSigningMachine (inner machine)
theorem log_length {α : Type} (p : MAC.Params) (I : Impl MAC.sig) (km : W) (a : P 1 α) (n : ℕ) (quota : a.IsQueryBounded n)
    (s : List (W × W)) (z : α × List (W × W)) (hz : z∈(ProbOracleComp.runWith (MAC.signOracle p I km) a s).support) :
    z.2.length≤ s.length+n := by
  induction quota generalizing s z with
  | pure x n =>
    rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at hz;subst z;simp
  | liftBind q c n _ ih =>
    cases q with
    | inl k =>
      change z ∈ (ProbOracleComp.runWith (MAC.signOracle p I km) (.liftBind (.inl k) c) s).support at hz
      rw [Split.runWith_liftBind_inl] at hz
      obtain ⟨i,_,hi⟩ := (PMF.mem_support_bind_iff ..).mp hz
      simpa using ih i _ _ hi
    | inr q =>
      change z ∈ (ProbOracleComp.runWith (MAC.signOracle p I km) (.liftBind (.inr q) c) s).support at hz
      rw [Split.runWith_liftBind_inr] at hz
      obtain ⟨r,hr,hi⟩ := (PMF.mem_support_bind_iff ..).mp hz
      have step : r.2.length≤ s.length+1 := by
        unfold MAC.signOracle at hr;split at hr
        · obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;simp
        · rw [PMF.mem_support_pure_iff] at hr;subst r;simp
      have lim := ih r.1 _ _ hi
      change z.2.length≤ s.length+(n+1)
      omega
noncomputable def forgery (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (j : ℕ) (b : Bool) (ke : W) :=
  EtM.OneTime.forge p.mac I (machine p E ke b A (I.machine MAC.Alg.sign).time j)
noncomputable def score (p : MAC.Params) (I : Impl MAC.sig) (km : W) (D : PMF (W × List (W × W))) :=
  (D.bind (fun r => if r.2.length≤1 then MAC.forgeryWins p I km r.2 r.1 else PMF.pure false)) true
theorem uncap (p : MAC.Params) (I : Impl MAC.sig) (km : W) (a : P 1 W) (quota : a.IsQueryBounded 1) :
    score p I km (ProbOracleComp.runWith (MAC.signOracle p I km) a []) =
      ((ProbOracleComp.runWith (MAC.signOracle p I km) a []).bind (fun z => MAC.forgeryWins p I km z.2 z.1)) true := by
  apply congrArg (fun μ : PMF Bool => μ true)
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro z hz
  exact if_pos (show z.2.length≤1 by simpa using log_length p I km a 1 quota [] z hz)
theorem fixed (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (j : ℕ) (b : Bool) (ke km : W) :
      (((machine p E ke b A (I.machine MAC.Alg.sign).time j).runWith (MAC.signOracle p.mac I km) (MAC.paramsWord p.mac) []).bind
        (fun r => if r.2.length≤1 then MAC.forgeryWins p.mac I km r.2 r.1 else PMF.pure false)) true =
        OneAssociatedStop.trial p E I ke km b (A.machine.runOracle A.time (publicWord p)) [] j := by
    let a := A.machine.runOracle A.time (publicWord p)
    let pg := OneAssociatedStop.select p E ke b a [] j
    have q : pg.IsQueryBounded 1 := OneAssociatedStop.quota p E ke b a [] j
    have h := OneAssociatedSigningMachine.run (MAC.signOracle p.mac I km) p E ke b A (I.machine MAC.Alg.sign).time j
      (OneAssociatedHostLaw.replies p.mac I km) (MAC.paramsWord p.mac) []
    exact (congrArg (score p.mac I km) h).trans (uncap p.mac I km pg q)
theorem probability (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (j : ℕ) (b : Bool) :
    OneAssociatedCCA.risk p E I b A j = prob ((uniformWord p.cipher.keyLen).bind (forgery p E I A j b)) (·=true) := by
  unfold OneAssociatedCCA.risk keys
  rw [RejectionGuess.avg_bind]
  simp only [RejectionGuess.avg_map,OneAssociatedUnion.chances]
  unfold prob
  rw [show {a : Bool | a=true}={true} from rfl,PMF.toOuterMeasure_apply_singleton]
  apply congrArg ENNReal.toReal
  unfold avg forgery EtM.OneTime.forge
  rw [PMF.bind_apply]
  apply tsum_congr
  intro ke
  rw [PMF.bind_apply]
  congr 1
  apply tsum_congr
  intro km
  exact congrArg ((uniformWord p.mac.keyLen km) * ·) (fixed p E I A j b ke km).symm
end Foundations.OneAssociatedSigningTrial
