import Definitions.Def_Foundations_ThresholdVESSHonestAffine
import Definitions.Def_Foundations_ThresholdVESSSaltedChecker

/-! A bounded-coin honest dealer samples an initial transcript on the native
zero-challenge tape, hashes its commitment and salt, and updates that same
transcript with the private witness. The statistical loss is independent
of cache occupancy, even when an address is repeated. -/
set_option maxHeartbeats 1500000
namespace Foundations.ThresholdVESSHonestSeed
open SigabaNeo Cslib Cslib.Probability ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSFirstRound ThresholdVESSHonestAffine
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)

private theorem canonical (hd : q≤2^d) (s : Strategy (Additive H) q N d) (good : s∈(first g pk x a r).support)
    (c : ZMod q) : transcript H g pk x (plan g pk x a r) c (scalarAt H (answer s c))=answer s c := by
  have inSim : answer s c∈(ThresholdVESSSigma.simulate g pk x (plan g pk x a r) c).support := by
    rw [ThresholdVESSSigma.simulation _ _ _ _ _ _ hd,←ThresholdVESSFirstRound.view]
    exact (PMF.mem_support_map_iff ..).mpr ⟨s,good,rfl⟩
  rw [←ThresholdVESSSimPrecision.ideal H g pk x (plan g pk x a r) c] at inSim
  obtain ⟨R,_,eq⟩ := (PMF.mem_support_map_iff ..).mp inSim
  rw [←eq]
  congr 1
  funext j
  rcases j with ⟨ij,l⟩|i
  · fin_cases l <;> rfl
  · rfl

noncomputable def advance (w b : ℕ) (raw ch : Word) :=
  let B := plan g pk x a r
  let c := ThresholdVESSSaltedROM.challenge q ch
  output H g pk x B w b c (transcript H g pk x B c
    (fun j => ThresholdVESSSaltedChecker.coins b raw j+c*slope x a r j))

noncomputable def seed (w b t : ℕ) := (ThresholdVESSFullTape.fullTape P k d w b t x).run
  (ThresholdVESSDealerBatch.packet H g pk w b (plan g pk x a r,(0 : ZMod q)))
noncomputable def prover (w b t n : ℕ) (h : ROM.Params) (s : ROM.State) :=
  real (seed H g pk x a r w b t) head (advance H g pk x a r w b) h n
    (ThresholdVESSSaltedROM.statement H g pk x w b (plan g pk x a r)) s

private theorem transport {α β : Type} (mu : PMF α) (f : α → β) (commit : β → Word)
    (respond : β → Word → Word) (honest : α → Word → Word) (h : ROM.Params) (n : ℕ) (label : Word)
    (s : ROM.State) (agree : ∀ z∈mu.support,∀ ch,respond (f z) ch=honest z ch) :
    real (mu.map f) commit respond h n label s=real mu (commit ∘ f) honest h n label s := by
  unfold real
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply,agree z hz]

private noncomputable def step (w b n : ℕ) (h : ROM.Params) (s : ROM.State) (raw : Word) :=
  (uniformWord n).bind fun salt =>
    let addr := ThresholdVESSProgrammedProof.addr (ThresholdVESSSaltedROM.statement H g pk x w b (plan g pk x a r)) (head raw) salt
    if addr.length≤h.maxInput then (hash h false addr s).map (fun z => (reply salt (advance H g pk x a r w b raw z.1),z.2))
    else PMF.pure ([],s)

private theorem update (w b : ℕ) (hb : q≤2^b) (hd : q≤2^d) (z : Strategy (Additive H) q N d)
    (hz : z∈(first g pk x a r).support) (ch : Word) :
    let B := plan g pk x a r
    let code := ThresholdVESSSaltedROM.encoded H g pk x B w b
    advance H g pk x a r w b (code z []) ch=code z ch := by
  intro B code
  have zero : ThresholdVESSSaltedChecker.coins b (code z [])=scalarAt H (answer z 0) := by
    simp only [code,ThresholdVESSSaltedROM.encoded,ThresholdVESSSaltedROM.challenge,Schnorr.cval,List.foldr_nil,Nat.cast_zero]
    calc _ = ThresholdVESSSaltedChecker.coins b (output H g pk x B w b 0 (transcript H g pk x B 0 (scalarAt H (answer z 0)))) := by rw [canonical H g pk x a r hd z hz 0]
         _ = _ := ThresholdVESSSaltedChecker.recover H g pk x B w b hb 0 _
  let c := ThresholdVESSSaltedROM.challenge q ch
  change output H g pk x B w b c (transcript H g pk x B c (fun j => ThresholdVESSSaltedChecker.coins b (code z []) j+c*slope x a r j))=_
  rw [zero,←funext (response H g pk x a r z hz c),canonical H g pk x a r hd z hz c]
  rfl

private theorem honest (w b n : ℕ) (hb : q≤2^b) (hd : q≤2^d) (h : ROM.Params) (s : ROM.State) :
    let code := ThresholdVESSSaltedROM.encoded H g pk x (plan g pk x a r) w b
    (((first g pk x a r).map (fun z => code z [])).bind (step H g pk x a r w b n h s))=
      ThresholdVESSSaltedROM.prover H g pk x a r w b n h s := by
  intro code
  exact transport (first g pk x a r) (fun z => code z []) head (advance H g pk x a r w b)
    code h n (ThresholdVESSSaltedROM.statement H g pk x w b (plan g pk x a r)) s
    (update H g pk x a r w b hb hd)

theorem law (w b t n : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (h : ROM.Params) (s : ROM.State) :
    CloseTo (prover H g pk x a r w b t n h s) (ThresholdVESSSaltedROM.prover H g pk x a r w b n h s)
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  let B := plan g pk x a r
  let code := ThresholdVESSSaltedROM.encoded H g pk x B w b
  have eq : (ThresholdVESSSigma.simulate g pk x B 0).map (output H g pk x B w b 0)=
      (first g pk x a r).map (fun z => code z []) := by
    rw [ThresholdVESSSigma.simulation _ _ _ _ _ _ hd,←ThresholdVESSFirstRound.view,PMF.map_comp]
    simp only [code,ThresholdVESSSaltedROM.encoded,ThresholdVESSSaltedROM.challenge,Schnorr.cval,List.foldr_nil,Nat.cast_zero,Function.comp_def]
  let S := step H g pk x a r w b n h s
  have native : CloseTo (seed H g pk x a r w b t) ((ThresholdVESSSigma.simulate g pk x B 0).map (output H g pk x B w b 0)) _ :=
    ThresholdVESSFullTape.close H g pk x B w b t hw hn hb 0
  rw [eq] at native
  have lift := native.bind_left S
  have full := honest H g pk x a r w b n (by omega) hd h s
  exact full ▸ lift
end Foundations.ThresholdVESSHonestSeed
