import Definitions.Def_Foundations_ThresholdSignatureOutput
import Definitions.Def_Foundations_ThresholdSessionInit
import Definitions.Def_Foundations_NonceRouteWorkspace

/-! # The four ports of the one-channel threshold signature simulator -/
namespace Foundations.ThresholdSignaturePorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine EtMR ElGamalM GGMHM CSM
open GenericThresholdSig (Word)
open ThresholdSignatureSession (Session Phase enc)
open ThresholdSigningPort (first space)
open ThresholdBatchTransaction (finish)
open NonceRouteWorkspace (carrier padded pad_left pad_right)

structure Data where
  p : ThresholdSig.Params
  b : Signature.Params
  signer : Impl Signature.sig
  j : Fin p.n
  left : List ℕ
  right : List ℕ
  shares : Word
  before : Word
  afterKey : Word
  viewBound : ℕ
  outputTime : ℕ
  T : ℕ
  B : ℕ

namespace Data
variable (D : Data)
noncomputable def key (i : ℕ) := Threshold.share D.p.n D.shares i
noncomputable def aux := (D.left++D.right).map D.key
noncomputable def M := first D.b D.signer D.B D.aux
noncomputable def N := finish D.B D.left.length
noncomputable def Mc := padded D.M D.N
noncomputable def C := carrier (D.T+6*D.B+10)
def skip := (MultiTapeTM.frame (Signature.paramsWord D.b)).length
def pk (q : Word) := ThresholdSessionInit.embedded D.before D.afterKey D.skip D.viewBound q
def initial (q : Word) : Session := (D.pk q,.waiting)
noncomputable def submit (q : Word) :=
  GenericThresholdSig.Adaptive.submission D.p (Signature.cost D.signer) (D.j+1) (q.take (D.outputTime+1))

noncomputable def setupP := ThresholdSetupPort.program D.p.n (D.p.t-1) D.B (D.j+1) D.key
noncomputable def finishP := ThresholdSignatureGate.program (D.outputTime+1) D.p.n D.p.t (Signature.cost D.signer) (D.j+1)
def initP := ThresholdSessionInit.initP D.before D.afterKey D.skip D.viewBound

noncomputable def ports : Fin 4 → Relay.FwdRoutine (nT D.Mc) 1 :=
  ![ThresholdPaddedPort.routine 1 D.Mc D.T D.B D.setupP,
    ThresholdGuardedForward.routine D.Mc D.p.msgLens D.T D.B
      (ExchangeRoutine.clock D.C D.M D.N D.T D.B (space D.C D.M D.N) false)
      (ExchangeRoutine.engine D.C 0 D.Mc D.M D.N (pad_left ..) (pad_right ..) D.T D.B false),
    ThresholdPaddedPort.routine 1 D.Mc D.outputTime D.B D.finishP,
    ThresholdPaddedPort.routine 1 D.Mc D.T D.B D.initP]

theorem init_law {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) (s : Session)
    (hq : q.length≤D.T) (ht : D.T≤D.B) (hs : (enc s).length≤D.B) :
    Relay.FwdRuns O (D.ports 3) (Inline.layout q [] (enc s))
      (fun u => PMF.pure (Inline.layout q [] (enc (D.initial q)),u)) :=
  ThresholdPaddedPort.runs O D.Mc D.T D.B D.initP (ThresholdSessionInit.shape ..).1
    (ThresholdSessionInit.shape ..).2.1 q _ [] _ hq ht hs (ThresholdSessionInit.init_run ..)

theorem submit_law {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) (s : Session)
    (ht : D.outputTime+1≤D.B) (hs : (enc s).length≤D.B) :
    Relay.FwdRuns O (D.ports 2) (Inline.layout q [] (enc s))
      (fun u => PMF.pure (Inline.layout q (D.submit q) (enc s),u)) :=
  ThresholdSignatureOutput.capped O D.Mc D.outputTime D.B D.finishP (ThresholdSignatureGate.bounds ..).1
    (ThresholdSignatureGate.bounds ..).2.1 q _ _ _ ht hs
    (ThresholdSignatureGate.program_run D.p _ _ _ _ _ (List.length_take_le ..))

theorem setup_law {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) (s : Session)
    (hq : q.length≤D.T) (ht : D.T≤D.B) (hs : (enc s).length≤D.B)
    (hw : ∀ i ∈ GenericThresholdSig.IndexScan.indices D.p.n,(D.key i).length≤Signature.cost D.signer)
    (hv : D.p.n*(2*Signature.cost D.signer+1)≤D.B) :
    let r := ThresholdSignatureSession.setup D.p D.j D.shares q s
    Relay.FwdRuns O (D.ports 0) (Inline.layout q [] (enc s))
      (fun u => PMF.pure (Inline.layout q r.1 (enc r.2),u)) := by
  intro r
  apply ThresholdPaddedPort.runs O D.Mc D.T D.B D.setupP (ThresholdSetupPort.shape ..).1
    (ThresholdSetupPort.shape ..).2 q _ _ _ hq ht hs
  obtain ⟨pk,phase⟩ := s
  cases phase with
  | waiting =>
    have hpk : pk.length≤D.B := by simpa [enc,ThresholdSetupPacket.fresh] using (Nat.le_trans (Nat.le_succ _) hs)
    have h := ThresholdSetupPort.compiled_reply D.p.n (D.p.t-1) D.B (D.j+1) D.key q pk (hq.trans ht) hpk
      ((ThresholdSetupPort.shares_bound _ _ _ _ hw).trans hv)
    rw [ThresholdSetupPort.reply_game] at h
    have e := ThresholdSignatureSession.setup_waiting D.p D.j pk D.shares q
    change _ = ThresholdSetupPort.game D.p.n (D.p.t-1) (D.j+1) D.key q pk at e
    rw [←e] at h
    exact h
  | live w => exact ThresholdSetupPort.closed_session _ _ _ _ _ _ _ rfl
  | stopped => exact ThresholdSetupPort.closed_session _ _ _ _ _ _ _ rfl

theorem sign_law {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) (s : Session)
    (hq : q.length≤D.T) (ht : D.T≤D.B) (hs : (enc s).length≤D.B) (hb : 1≤D.B)
    (hl : D.j.val+1∉D.left) (hr : D.j.val+1∉D.right)
    (hk : ∀ f ∈ ThresholdSigningJobs.prefixes (Signature.paramsWord D.b) D.aux,f.length≤D.B)
    (hv : (D.left++D.right).length*(2*Signature.cost D.signer+1)≤D.B)
    (ho : ∀ u y,y∈(O (0,q) u).support → y.1.length≤D.B) :
    Relay.FwdRuns O (D.ports 1) (Inline.layout q [] (enc s))
      (if ThresholdSigningGate.allowed D.p.msgLens q (enc s) then
        fun u => (ThresholdOracleBatch.exchange (D.left++(D.j.val+1)::D.right) (D.j.val+1) (O (0,q) u)
          (fun i => Signature.sign D.b D.signer (D.key i) q)).map
          (fun z => (Inline.layout q (encodeTuple z.1) (enc s),z.2))
       else fun u => PMF.pure (Inline.layout q [] (enc s),u)) := by
  apply ThresholdSigningPort.query D.C O D.b D.signer D.B D.T D.p.msgLens D.left D.right (D.j.val+1)
    D.key q (enc s) D.Mc hl hr hq ht hb hs _ hk hv ho (pad_left ..) (pad_right ..)
  rw [C,NonceRouteWorkspace.width_eq];omega

end Data
end Foundations.ThresholdSignaturePorts
