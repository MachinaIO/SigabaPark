import Definitions.Def_Foundations_ThresholdCCASessionInit
import Definitions.Def_Foundations_NonceRouteWorkspace
import Definitions.Def_Foundations_ThresholdCCAPortRouting
import Definitions.Def_Foundations_ThresholdCCASession
import Definitions.Def_Foundations_ThresholdDecisionPort

/-! # The five ports of the compiled ordinary CCA adversary -/
namespace Foundations.ThresholdCCAPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib CSM EtMR GenericThresholdDecC NonceRouteWorkspace
open GenericThresholdSig (Word)
open ThresholdCCASession (Session encode)
open ThresholdCCAPortRouting (Port)

structure Data where
  p : ThresholdDec.Params
  b : PKE.Params
  sharing : Impl SecretSharing.sig
  cipher : Impl PKE.sig
  k : ℕ
  j : Fin p.n
  outer : Bool
  left : List (Fin p.n)
  right : List (Fin p.n)
  secret : Fin p.n → Word
  before : Word
  afterKey : Word
  K : ℕ
  T : ℕ
  B : ℕ

namespace Data
variable (D : Data)
noncomputable def indexed (i : Fin D.p.n) := GenericThresholdSig.SecurityTrace.hidden D.j
  (fun v => GenericThresholdDec.serverKey v.val (D.secret v)) i
noncomputable def ids := encodeTuple (List.ofFn D.indexed)
noncomputable def key (i : ℕ) := Threshold.share D.p.n D.ids i
noncomputable def aux := (D.left++D.right).map D.indexed

noncomputable def M := ThresholdCCAChallengePort.first D.p D.b D.sharing D.cipher D.B D.k D.j D.outer
noncomputable def N := ThresholdCCAResume.machine D.B D.j
noncomputable def U := ThresholdCCAOpenPrepare.machine D.p D.b D.sharing D.cipher D.B D.j D.aux
noncomputable def V := ThresholdCCAOpenResume.machine D.B D.j
noncomputable def Mc := padded (padded D.M D.N) (padded D.U D.V)
noncomputable def C := carrier (D.T+20*D.B+30)

theorem capacity : D.T+20*D.B+30≤nn D.C := by rw [C,width_eq];omega
theorem mPad : D.M.tapes≤D.Mc.tapes := (pad_left D.M D.N).trans (pad_left ..)
theorem nPad : D.N.tapes≤D.Mc.tapes := (pad_right D.M D.N).trans (pad_left ..)
theorem uPad : D.U.tapes≤D.Mc.tapes := (pad_left D.U D.V).trans (pad_right ..)
theorem vPad : D.V.tapes≤D.Mc.tapes := (pad_right D.U D.V).trans (pad_right ..)

noncomputable def encPort : Port D.Mc := ExchangeRoutine.routine D.C PKE.encOp D.Mc D.M D.N D.mPad D.nPad
  D.T D.B (4*nn D.C+4+D.M.cost+D.N.cost) false
noncomputable def decPort : Port D.Mc := ExchangeRoutine.routine D.C PKE.decOp D.Mc D.U D.V D.uPad D.vPad
  D.T D.B (4*nn D.C+4+D.U.cost+D.V.cost) false

def pk (q : Word) := ThresholdCCASessionInit.embedded D.before D.afterKey q
def initial (q : Word) : Session := (D.pk q,.fresh,[])
noncomputable def setupP := ThresholdSetupPort.program D.p.n (D.p.t-1) D.B (D.j+1) D.key
def initP := ThresholdCCASessionInit.code D.T D.before D.afterKey

noncomputable def ports : Fin 5 → Port D.Mc :=
  ![ThresholdPaddedPort.routine 2 D.Mc D.T D.B D.setupP,
    ThresholdCCAPortRouting.guarded D.p true D.Mc D.T D.B D.K D.encPort,
    ThresholdCCAPortRouting.opening D.p (PKE.cost (base D.b D.cipher)) D.Mc D.T D.B D.K D.decPort,
    ThresholdPaddedPort.routine 2 D.Mc D.T D.B ThresholdDecisionPort.program,
    ThresholdPaddedPort.routine 2 D.Mc D.T D.B D.initP]

theorem init_law {τ : Type} (O : Adaptive.Host τ) (q : Word) (s : Session)
    (hq : q.length≤D.T) (ht : D.T≤D.B) (hs : (encode s).length≤D.B) :
    Relay.FwdRuns O (D.ports 4) (Inline.layout q [] (encode s))
      (fun u => PMF.pure (Inline.layout q [] (encode (D.initial q)),u)) :=
  ThresholdPaddedPort.runs O D.Mc D.T D.B D.initP (ThresholdCCASessionInit.bounds ..).1 (ThresholdCCASessionInit.bounds ..).2.1
    q _ [] _ hq ht hs (ThresholdCCASessionInit.run _ _ _ _ _ hq)

theorem finish_law {τ : Type} (O : Adaptive.Host τ) (q : Word) (s : Session)
    (hq : q.length≤D.T) (ht : D.T≤D.B) (hs : (encode s).length≤D.B) :
    Relay.FwdRuns O (D.ports 3) (Inline.layout q [] (encode s))
      (fun u => PMF.pure (Inline.layout q (ThresholdDecisionPort.answer q (encode s)) (encode s),u)) := by
  apply ThresholdPaddedPort.runs O D.Mc D.T D.B ThresholdDecisionPort.program _ _ q _ _ _ hq ht hs
    (ThresholdDecisionPort.denote_run ..)
  · simp [ThresholdDecisionPort.program,LoopFree,Prog.nop]
  · rfl

theorem enc_active {τ : Type} (O : Adaptive.Host τ) (ks : List Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog)
    (m₀ m₁ d : Word) (ht : D.T≤D.B) (hb : 1≤D.B) (hq : (encodeTuple [m₀,m₁,d]).length≤D.T)
    (syn : ThresholdCCAAdmission.admitted D.p true D.T (encodeTuple [m₀,m₁,d])=true)
    (pw : (SecretSharing.paramsWord GenericThresholdDec.words (GenericThresholdDec.sp D.p)).length≤D.B)
    (hs : (ThresholdCCAIngress.live (encodeTuple ks) (encFinset L) (ThresholdCCAReplay.history log)).length≤D.B)
    (hk : log.length≤D.K) (hw : ∀ z∈log,z.2.length≤D.B)
    (fit : ∀ w∈(SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp D.p) D.sharing (if D.outer then m₁ else m₀)).support,
      ThresholdCCAPrepare.Fits D.p D.b D.cipher D.B D.k D.j L ks w d (ThresholdCCAIngress.live (encodeTuple ks) (encFinset L) (ThresholdCCAReplay.history log)))
    (ans : ∀ q u y,y∈(O (PKE.encOp,q) u).support → y.1.length≤D.B) :
    let pk := encodeTuple ks
    let st := ThresholdCCAIngress.live pk (encFinset L) (ThresholdCCAReplay.history log)
    let q := encodeTuple [m₀,m₁,d]
    Relay.FwdRuns O (D.ports 1) (Inline.layout q [] st)
      (if log.length<D.K then fun u => (Adaptive.encrypt D.p D.b D.sharing D.cipher D.k D.j L pk (if D.outer then m₁ else m₀) d O log u).map
        (fun r => (Inline.layout q r.1 (ThresholdCCAIngress.live pk (encFinset L) (ThresholdCCAReplay.history r.2.1)),r.2.2))
       else ThresholdCCAPortRouting.reply D.Mc q [] st) := by
  intro pk st q
  have hd : d.length≤D.B := by have lim := hq.trans ht;simp [GGM.length_encodeTuple'] at lim;omega
  have both := ThresholdCCAChallengePort.complete D.C O D.p D.b D.sharing D.cipher D.B D.k D.T D.j L ks D.outer m₀ m₁ d log D.Mc
    D.mPad D.nPad D.capacity pw (hq.trans ht) hq hs fit ans
  let H := D.ports 1
  apply ThresholdCCABranch.forwards O D.Mc H.machine H.time q st _
  change ThresholdCCABranch.Cert O D.Mc (ThresholdCCAPortRouting.guarded D.p true D.Mc D.T D.B D.K D.encPort).machine (ThresholdCCAPortRouting.guarded D.p true D.Mc D.T D.B D.K D.encPort).time q st _
  by_cases cut : log.length<D.K <;> simpa [cut,st,pk,q] using ThresholdCCAPortRouting.live_run O D.p true D.Mc D.T D.B D.K D.encPort
    pk (encFinset L) q [] d log _ hq ht hb hs syn (by simp) (by simp) hd hk hw (fun _ =>
      ThresholdCCABranch.certify O D.Mc D.encPort.machine D.encPort.time q st _ both.1 both.2)

end Data
end Foundations.ThresholdCCAPorts
