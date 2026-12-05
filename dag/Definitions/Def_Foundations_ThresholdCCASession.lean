import Definitions.Def_Foundations_ThresholdCCAChallengeWidth
import Definitions.Def_Foundations_ThresholdCCAHistoryProjection
import Definitions.Def_Foundations_ThresholdSignatureSession

/-! # Exact clocked adaptive CCA game on the encoded public key and private journal -/
namespace Foundations.ThresholdCCASession
open SigabaNeo Cslib GenericThresholdDecC Threshold
open GenericThresholdSig (Word)
open Adaptive (Private Phase Host)
open ThresholdCCAHistoryProjection (erase project)

abbrev Session := Word × Private

def encode : Session → Word
  | (pk,.fresh,_) => ThresholdSetupPacket.fresh pk
  | (pk,.active L,log) => ThresholdCCAIngress.live pk (encFinset L) (ThresholdCCAReplay.history log)
  | (_,.aborted,_) => []

noncomputable def cap {τ : Type} (K : ℕ) (H : Fin 3 × Word → StateT (Private × τ) PMF Word) :
    Fin 3 × Word → StateT (Private × τ) PMF Word := fun q s =>
  if q.1=ThresholdDec.encOp ∧ K≤s.1.2.length then PMF.pure ([],s) else H q s

theorem original_cap {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk ids : Word) (sk : Fin p.n → Word) (outer : Bool)
    (O : Host τ) (A : Machine 3) (u : τ) :
    let H := Adaptive.handler p b S E k j pk ids sk outer O
    A.runWith H (ThresholdDec.paramsWord p) ((.fresh,[]),u)=
      A.runWith (cap A.time H) (ThresholdDec.paramsWord p) ((.fresh,[]),u) := by
  intro H
  have budget := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (ThresholdDec.paramsWord p)).1
  apply PKE.runWith_congr_budget H _ (fun s => s.1.2.length) A.time _ _
    (budget.of_le (fun _ => le_rfl)) ((.fresh,[]),u) (by simp)
  · intro q s h;simp [cap,Nat.not_le_of_gt h]
  · intro q s y hy
    rcases Adaptive.growth p b S E k j pk ids sk outer O q s y hy with h|⟨c,d,h⟩ <;> simp [h]

def strip {τ : Type} (s : Session × τ) : Private × τ := (s.1.2,s.2)
def put {τ : Type} (pk : Word) (s : Private × τ) : Session × τ := ((pk,s.1),s.2)

noncomputable def step {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (K k : ℕ) (j : Fin p.n) (ids : Word) (raw : Fin p.n → Word) (outer : Bool) (O : Host τ) :
    Fin 3 × Word → StateT (Session × τ) PMF Word := fun q s =>
  (cap K (ThresholdCCAHistoryProjection.handler p b S E k j s.1.1 ids raw outer O) q (strip s)).map
    (fun r => (r.1,put s.1.1 r.2))

theorem attach {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (K k : ℕ) (j : Fin p.n) (pk ids : Word) (sk : Fin p.n → Word) (outer : Bool) (O : Host τ)
    (A : Machine 3) (u : τ) :
    (A.runWith (step p b S E K k j ids sk outer O) (ThresholdDec.paramsWord p) ((pk,.fresh,[]),u)).map
      (fun r => (r.1,strip r.2)) =
    A.runWith (cap K (ThresholdCCAHistoryProjection.handler p b S E k j pk ids sk outer O))
      (ThresholdDec.paramsWord p) ((.fresh,[]),u) := by
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ strip (fun s => s.1.1=pk)
  · intro q s hs a s' hy
    obtain ⟨v,_,eqn⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (congrArg (fun z : Word × Session × τ => z.2.1.1) eqn).symm.trans hs
  · intro q s hs
    simp only [step,PMF.map_comp,Function.comp_def,strip,put,hs]
    exact PMF.map_id _
  · rfl

theorem transcript (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk ids : Word) (raw : Fin p.n → Word) (outer bit : Bool) (A : Machine 3)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (domain : Adaptive.Domain p b S) (hc : PKE.Correct b E)
    (hk : (share p.n pk (j+1),raw j)∈(PKE.keyGen b E).support) :
    let O := PKE.ccaOracle b E false bit (share p.n pk (j+1)) (raw j)
    let sk := GenericThresholdSig.SecurityTrace.hidden j raw
    (A.runWith (Adaptive.handler p b S E k j pk ids sk outer O) (ThresholdDec.paramsWord p) ((.fresh,[]),[])).map
      (fun r => (r.1,project r.2)) =
    (A.runWith (step p b S E A.time k j ids sk outer O) (ThresholdDec.paramsWord p) ((pk,.fresh,[]),[])).map
      (fun r => (r.1,strip r.2)) := by
  intro O sk
  rw [attach,original_cap]
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ project (Adaptive.Valid p b E pk j)
  · intro q s hs a s' hy
    unfold cap at hy
    split at hy
    · obtain eqn := (PMF.mem_support_pure_iff ..).mp hy
      rw [show s'=s from congrArg Prod.snd eqn];exact hs
    · rw [Adaptive.step_equal p b S E k j pk ids raw outer bit width domain hc hk q s hs] at hy
      exact Adaptive.ideal_keeps p b S E k j pk ids raw outer bit width domain q s hs (a,s') hy
  · intro q s hs
    have len : (project s).1.2.length=s.1.2.length := by simp [project,erase]
    by_cases h : q.1=ThresholdDec.encOp ∧ A.time≤s.1.2.length
    · simp [cap,len,h,PMF.pure_map]
    · simp only [cap,len,if_neg h]
      exact ThresholdCCAHistoryProjection.step_law p b S E k j pk ids sk outer bit _ _ q s hs.1
  · exact ⟨rfl,by simp [Hybrid.Witnessed],by intro _ h;cases h⟩

end Foundations.ThresholdCCASession
