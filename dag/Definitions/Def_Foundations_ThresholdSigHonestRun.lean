import Definitions.Def_Foundations_ThresholdSigAdaptive
import Definitions.Def_Foundations_ThresholdOracleProjection

/-! # Honest-index projection of the actual eager threshold signing experiment -/
namespace Foundations.GenericThresholdSig.Adaptive
open SigabaNeo Cslib Threshold SecurityTrace ThresholdOracleProjection
abbrev Summary := Mode × List Word

def alive (s : Summary) : Option Summary := if s.1=.aborted then none else some s

open Classical in
noncomputable def traceView (j : ℕ) (s : St) : Option Summary :=
  if s.1.keys=none then some (.fresh,s.1.queried) else
    if j ∈ s.2 then none else some (.active,s.1.queried)

def consistent (K : Keys) (s : St) := s.1.keys=none ∨ s.1.keys=some K

theorem consistent_step (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (K : Keys) (q : Fin 2 × Word)
    (s : St) (hs : consistent K s) (y : Word × St) (hy : y ∈ (eager p I K q s).support) :
    consistent K y.2 := by
  cases hr : request p q s with
  | none =>
    rw [eager,hr] at hy
    unfold consistent
    rw [keys_unchanged p I q s hr y hy]
    exact hs
  | some L =>
    have e : y=installed p K L s := by simpa [eager,hr] using hy
    rw [e]
    exact Or.inr rfl

noncomputable def stopped (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : Fin p.n) (pk sk : Word)
    (q : Fin 2 × Word) : StateT (Option Summary) PMF Word := fun s => match s with
  | none => PMF.pure ([],none)
  | some z => (reference p I j pk sk q z).map (fun r => (r.1,alive r.2))

theorem stopped_dead (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : Fin p.n) (pk sk : Word)
    (q : Fin 2 × Word) (y : Word × Option Summary) (hy : y ∈ (stopped p I j pk sk q none).support) :
    y.2=none := by
  obtain rfl : y=([],none) := by simpa [stopped] using hy
  rfl

theorem trace_step (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : Fin p.n) (pk sk : Word)
    (q : Fin 2 × Word) (s : St) (hs : consistent (pk,pk,sk) s) :
    (eager p I (pk,pk,sk) q s).map (observe (traceView (j.val+1))) =
      (stopped p I j pk sk q (traceView (j.val+1) s)).map (observe id) := by
  classical
  rcases s with ⟨⟨keys,msgs⟩,L⟩
  rcases hs with empty | installedKey
  · change keys=none at empty
    subst keys
    by_cases hop : q.1=ThresholdSig.setupOp
    · cases hL : decodeSet q.2 with
      | none => simp [eager,request,SecurityTrace.oracle,record,ThresholdSig.thOracle,traceView,stopped,
          reference,setup,hop,hL,observe,alive]
      | some L' =>
        by_cases ok : IsIndexSet p.n (p.t-1) L' <;> by_cases bad : j.val+1 ∈ L' <;>
          simp [eager,request,SecurityTrace.oracle,record,ThresholdSig.thOracle,traceView,stopped,
            reference,setup,hop,hL,ok,bad,observe,alive,installed]
    · simp [eager,request,SecurityTrace.oracle,record,ThresholdSig.thOracle,traceView,stopped,
        reference,hop,observe,alive]
  · change keys=some (pk,pk,sk) at installedKey
    subst keys
    by_cases hop : q.1=ThresholdSig.setupOp <;> by_cases hm : ThresholdSig.IsMsg p q.2 <;>
      by_cases bad : j.val+1 ∈ L <;>
      simp [eager,request,SecurityTrace.oracle,record,ThresholdSig.thOracle,traceView,stopped,
        reference,hop,hm,bad,observe,alive,PMF.map_comp,Function.comp_def]
    all_goals apply Glue.map_eq_pure_of_support <;> intros <;> rfl

theorem honest_run (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : Fin p.n) (pk sk : Word)
    (A : Machine 2) :
    (A.runWith (eager p I (pk,pk,sk)) (ThresholdSig.paramsWord p) (({} : ThresholdSig.GameState),∅)).map
      (observe (traceView (j.val+1))) =
    (A.runWith (stopped p I j pk sk) (ThresholdSig.paramsWord p) (some (.fresh,[]))).map (observe id) := by
  exact adaptive _ _ _ (consistent _) (consistent_step p I (pk,pk,sk)) (stopped_dead p I j pk sk)
    (trace_step p I j pk sk) (A.machine.runOracle A.time _) _ (Or.inl rfl)

theorem reference_run (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : Fin p.n) (pk sk : Word)
    (A : Machine 2) :
    A.runWith (stopped p I j pk sk) (ThresholdSig.paramsWord p) (some (.fresh,[])) =
    (A.runWith (reference p I j pk sk) (ThresholdSig.paramsWord p) (.fresh,[])).map
      (fun r => (r.1,alive r.2)) := by
  apply Relay.runWith_stateMap _ _ alive _ (A.machine.runOracle A.time _) (Mode.fresh,[])
  intro q s
  by_cases h : s.1=.aborted
  · simp [alive,h,stopped,reference]
  · simp [alive,h,stopped]

theorem simulated_transcript (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens)
    (keys : Fin p.n → Key) (hk : ∀ i, keys i ∈ (Signature.keyGen b S).support)
    (j : Fin p.n) (A : Machine 2) (pk : Word) :
    let sk := encodeTuple (List.ofFn fun i => (keys i).2)
    let masked := encodeTuple (List.ofFn (SecurityTrace.hidden j fun i => (keys i).2))
    (A.runWith (eager p I (pk,pk,sk)) (ThresholdSig.paramsWord p) (({} : ThresholdSig.GameState),∅)).map
      (observe (traceView (j.val+1))) =
    (A.runWith (handler p b S j pk masked (Signature.signOracle b S none (keys j).2))
      (ThresholdSig.paramsWord p) (.fresh,[])).map (observe (fun s => alive (view s))) := by
  intro sk masked
  rw [honest_run,reference_run,run_law p b S I B law lens keys hk j pk A,PMF.map_comp,PMF.map_comp]
  rfl

/-- The component that the simulator submits to the ordinary verifier. -/
noncomputable def candidate (p : ThresholdSig.Params) (B j : ℕ) (out : Word) : Option (Word × Word) := do
  let [m,w] ← decodeArgs 2 out | none
  let v ← extract p.n p.t B j w
  return (m,v)

/-- Success of the extracted ordinary forgery, using only the projected transcript. -/
def extracted (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B j : ℕ) (pk : Word) : Option (Word × Summary) → Prop
  | some (out,.active,log) =>
    ∃ m v, candidate p B j out = some (m,v) ∧ m ∉ log ∧ ThresholdSig.IsMsg p m ∧ ok b S (share p.n pk j) m v
  | _ => False

theorem finish_good (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B j : ℕ) (pk sk : Word) (r : Word × St)
    (hs : consistent (pk,pk,sk) r.2) (o : ThresholdSig.Outcome) (ho : o ∈ (finish p I (r.1,r.2.1)).support) :
    good p b S B j (o,r.2) ↔ extracted p b S B j pk (observe (traceView j) r) := by
  classical
  rcases r with ⟨out,⟨⟨keys,msgs⟩,L⟩⟩
  rcases hs with empty | installedKey
  · change keys=none at empty
    subst keys
    obtain rfl : o=(none,msgs,[]) := by simpa [finish] using ho
    simp [good,observe,traceView,extracted]
  · change keys=some (pk,pk,sk) at installedKey
    subst keys
    unfold finish at ho
    dsimp only at ho
    split at ho
    · next K m w hk eq =>
        obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
        by_cases bad : j ∈ L
        · simp [good,observe,traceView,bad,extracted]
        · cases hvv : extract p.n p.t B j w <;> simp [good,observe,traceView,bad,extracted,candidate,eq,hvv]
          all_goals aesop
    · next failed =>
        obtain rfl := (PMF.mem_support_pure_iff ..).mp ho
        have no : candidate p B j out=none := by
          unfold candidate
          cases hd : decodeArgs 2 out with
          | none => rfl
          | some args =>
            match args with
            | [] | [_] | _::_::_::_ => rfl
            | [m,w] => exact False.elim (failed (pk,pk,sk) m w rfl hd)
        by_cases bad : j ∈ L <;> simp [good,observe,traceView,bad,extracted,no]

open Classical in
theorem fixed_key_success (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens)
    (keys : Fin p.n → Key) (hk : ∀ i, keys i ∈ (Signature.keyGen b S).support)
    (j : Fin p.n) (A : Machine 2) (pk : Word) :
    let sk := encodeTuple (List.ofFn fun i => (keys i).2)
    let masked := encodeTuple (List.ofFn (SecurityTrace.hidden j fun i => (keys i).2))
    let win := fun z => decide (extracted p b S B (j.val+1) pk z)
    (eagerExperiment p I A (pk,pk,sk)).map (fun y => decide (good p b S B (j.val+1) y)) =
      (A.runWith (handler p b S j pk masked (Signature.signOracle b S none (keys j).2))
        (ThresholdSig.paramsWord p) (.fresh,[])).map (fun r => win (observe (fun s => alive (view s)) r)) := by
  intro sk masked win
  have tr := congrArg (PMF.map win) (simulated_transcript p b S I B law lens keys hk j A pk)
  simp only [PMF.map_comp,Function.comp_def] at tr
  refine Eq.trans ?_ tr
  unfold eagerExperiment
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [PMF.map_comp]
  apply Glue.map_eq_pure_of_support
  intro o ho
  have inv := ProbOracleComp.runWith_invariant _ (consistent (pk,pk,sk)) (fun q s hs a t ht =>
    consistent_step p I _ q s hs (a,t) ht) (A.machine.runOracle A.time _) _ (Or.inl rfl) r.1 r.2 hr
  apply Bool.decide_congr
  exact (finish_good p b S I B (j.val+1) pk sk r inv o ho)

end Foundations.GenericThresholdSig.Adaptive
