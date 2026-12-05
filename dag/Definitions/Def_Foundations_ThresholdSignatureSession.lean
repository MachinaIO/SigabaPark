import Definitions.Def_Foundations_ThresholdSetupGame
import Definitions.Def_Foundations_ThresholdSigningQuery
import Definitions.Def_Foundations_ThresholdSignatureSubmission

/-! # Joint adaptive game for the compiled signature session -/
namespace Foundations.ThresholdSignatureSession
open SigabaNeo Cslib Threshold GenericThresholdSig
open ThresholdSetupPacket (fresh installed)
inductive Phase | waiting | live (corruption : Word) | stopped deriving DecidableEq
abbrev Session := Word × Phase
def mode : Phase → Adaptive.Mode
  | .waiting => .fresh | .live _ => .active | .stopped => .aborted

def enc : Session → Word
  | (pk,.waiting) => fresh pk
  | (pk,.live q) => installed pk q
  | (_,.stopped) => []

def remember (q : Word) : Adaptive.Mode → Phase
  | .fresh => .waiting | .active => .live q | .aborted => .stopped

theorem remember_mode (q : Word) (m : Adaptive.Mode) : mode (remember q m)=m := by cases m <;> rfl

open Classical in
noncomputable def setup (p : ThresholdSig.Params) (j : Fin p.n) (shares q : Word) (s : Session) :
    Word × Session :=
  match s.2 with
  | .waiting => let r := Adaptive.setup p j s.1 shares q; (r.1,s.1,remember q r.2)
  | _ => ([],s)

theorem setup_waiting (p : ThresholdSig.Params) (j : Fin p.n) (pk shares q : Word) :
    let r := setup p j shares q (pk,.waiting)
    (r.1,enc r.2)=ThresholdSetupPort.game p.n (p.t-1) (j+1) (share p.n shares) q pk := by
  classical
  dsimp only
  unfold setup Adaptive.setup ThresholdSetupPort.game
  cases h : decodeSet q with
  | none => simp [enc,remember]
  | some L =>
    by_cases ok : IsIndexSet p.n (p.t-1) L <;> by_cases bad : j.val+1∈L <;>
      simp [ok,bad,remember,enc,sharesAt]

theorem gate (p : ThresholdSig.Params) (s : Session) (m : Word) :
    ThresholdSigningGate.allowed p.msgLens m (enc s) = decide (mode s.2=.active ∧ ThresholdSig.IsMsg p m) := by
  obtain ⟨pk,phase⟩ := s
  cases phase <;> simp [enc,mode,ThresholdSigningGate.allowed,fresh,installed,ThresholdSig.IsMsg,HasLen]

noncomputable def step {τ : Type} (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (shares : Word) (host : Fin 1 × Word → StateT τ PMF Word) :
    Fin 2 × Word → StateT (Session × τ) PMF Word := fun q (s,u) =>
  if q.1=ThresholdSig.setupOp then let r := setup p j shares q.2 s; PMF.pure (r.1,r.2,u)
  else if ThresholdSigningGate.allowed p.msgLens q.2 (enc s) then
    (ThresholdOracleBatch.exchange ((Finset.Icc 1 p.n).sort (· ≤ ·)) (j.val+1) (host (0,q.2) u)
      (fun i => Signature.sign b S (share p.n shares i) q.2)).map (fun r => (encodeTuple r.1,s,r.2))
  else PMF.pure ([],s,u)

theorem fixes_key {τ : Type} (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (shares : Word) (host : Fin 1 × Word → StateT τ PMF Word)
    (q : Fin 2 × Word) (s : Session × τ) (r : Word × Session × τ)
    (h : r ∈ (step p b S j shares host q s).support) : r.2.1.1=s.1.1 := by
  obtain ⟨⟨pk,phase⟩,u⟩ := s
  simp only [step] at h
  split at h
  · rw [PMF.mem_support_pure_iff] at h
    subst r;cases phase <;> rfl
  · split at h
    · obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h;rfl
    · rw [PMF.mem_support_pure_iff] at h;subst r;rfl

def project {τ : Type} (s : Session × τ) := (mode s.1.2,s.2)

theorem step_law {τ : Type} (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (shares : Word) (host : Fin 1 × Word → StateT τ PMF Word)
    (q : Fin 2 × Word) (s : Session × τ) :
    (step p b S j shares host q s).map (fun r => (r.1,project r.2)) =
      Adaptive.handler p b S j s.1.1 shares host q (project s) := by
  obtain ⟨⟨pk,phase⟩,u⟩ := s
  cases phase <;> by_cases op : q.1=ThresholdSig.setupOp <;> by_cases msg : ThresholdSig.IsMsg p q.2 <;>
    simp [step,op,msg,gate,setup,project,mode,Adaptive.handler,remember_mode,PMF.pure_map,PMF.map_comp,Function.comp_def]

  all_goals cases hh : (Adaptive.setup p j pk shares q.2).2 <;> simp [hh,remember]

theorem run {τ : Type} (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 2) (pk shares : Word) (host : Fin 1 × Word → StateT τ PMF Word) (u : τ) :
    (A.runWith (step p b S j shares host) (ThresholdSig.paramsWord p) ((pk,.waiting),u)).map
      (fun r => (r.1,project r.2)) =
    A.runWith (Adaptive.handler p b S j pk shares host) (ThresholdSig.paramsWord p) (.fresh,u) := by
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ project (fun s => s.1.1=pk)
  · intro q s hs a s' hy;exact (fixes_key _ _ _ _ _ _ q s (a,s') hy).trans hs
  · intro q s hs;simpa only [←hs] using step_law p b S j shares host q s
  · rfl

end Foundations.ThresholdSignatureSession
