import Definitions.Def_Foundations_ThresholdDecHonestRun

/-! # Adjacent CCA gaps as ordinary-host adaptive experiments -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Key Word iid iid_support)
open GenericThresholdDec (pack serverKey sp words)
open ThresholdOracleProjection (observe)
open Adaptive (Private Phase)

def hit : Option (Word × Private × List Word) → Bool
  | some (w,(.active _,_),_) => decide (w=[true])
  | _ => false

def unmaskedWin {p : ThresholdDec.Params} (j : Fin p.n) (y : Word × Session p) : Bool :=
  decide (y.1=[true] ∧ retain j y.2=none)

theorem hit_visible (p : ThresholdDec.Params) (j : Fin p.n) (y : Word × Session p) :
    hit (observe (visible p j) y)=unmaskedWin j y := by
  obtain ⟨q,⟨_|L,log⟩⟩ := y
  · simp [hit,observe,visible,unmaskedWin,retain]
  · by_cases h : j.val+1 ∈ L.val <;> simp [hit,observe,visible,unmaskedWin,retain,h]

/-- The target secret occurs only in the ordinary CCA challenger. -/
noncomputable def hosted (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer bit : Bool) (ks : List Key) (A : Machine 3) :=
  let pk := (pack ks).1
  let raw := fun i : Fin p.n => (ks.getD i.val ([],[])).2
  let hide := GenericThresholdSig.SecurityTrace.hidden j
  let ids := hide (fun i => serverKey i.val (raw i))
  let O := Adaptive.handler p b S E k j pk (encodeTuple (List.ofFn ids)) (hide raw) outer
    (PKE.ccaOracle b E false bit (share p.n pk (j+1)) (raw j))
  (A.runWith O (ThresholdDec.paramsWord p) ((.fresh,[]),[])).map (fun r => hit (observe alive r))

theorem hosted_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer bit : Bool) (A : Machine 3)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Adaptive.Domain p b S)
    (hc : PKE.Correct b E) :
    (averagedSession p b S E k (if bit then j.val+1 else j.val) outer A).map (unmaskedWin j) =
      (iid (PKE.keyGen b E) p.n).bind (fun ks => hosted p b S E k j outer bit ks A) := by
  rw [averagedSession,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro ks hks
  obtain ⟨hn,hk⟩ := iid_support _ _ _ hks
  have heq (i : Fin p.n) : (ks.getD i.val ([],[])).2 = secret p ks hn i := by
    rw [List.getD_eq_getElem _ _ (by rw [hn];exact i.isLt)];rfl
  have he := congrArg (PMF.map hit) (honest_run p b S E k j outer bit ks hn hk width legal hc A)
  simpa only [PMF.map_comp,Function.comp_def,hit_visible,hosted,heq] using he

theorem gap_hosted (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer : Bool) (A : Machine 3)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Adaptive.Domain p b S)
    (hc : PKE.Correct b E) :
    let win := fun bit => prob ((iid (PKE.keyGen b E) p.n).bind fun ks => hosted p b S E k j outer bit ks A) (·=true)
    Hybrid.chance p b S E k A outer j-Hybrid.chance p b S E k A outer (j.val+1) = win false-win true := by
  intro win
  have h (bit : Bool) : win bit=prob (averagedSession p b S E k (if bit then j.val+1 else j.val) outer A)
      (fun y => y.1=[true] ∧ retain j y.2=none) := by
    unfold win
    rw [← hosted_law p b S E k j outer bit A width legal hc,prob,prob,PMF.toOuterMeasure_map_apply]
    congr 2;ext y;simp [unmaskedWin]
  rw [h,h]
  exact honest_gap p b S E k j outer A

end Foundations.GenericThresholdDecC.KeyAverage
