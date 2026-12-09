import Definitions.Def_Foundations_ThresholdCCARecord
import Definitions.Def_Foundations_ThresholdDecAdaptiveRun

/-! # Erasing ciphertexts from the simulator's local replay table -/
namespace Foundations.ThresholdCCAHistoryProjection
open SigabaNeo Cslib GenericThresholdDecC Threshold
open GenericThresholdSig (Word)
open Adaptive (Phase Private Host)

def erase (log : Hybrid.ChallengeLog) : Hybrid.ChallengeLog := log.map (fun z => ([],z.2))
def project {τ : Type} (s : Private × τ) : Private × τ := ((s.1.1,erase s.1.2),s.2)

@[simp] theorem ads (log : Hybrid.ChallengeLog) : (erase log).map Prod.snd=log.map Prod.snd := by
  simp [erase,List.map_map,Function.comp_def]

theorem table (log : Hybrid.ChallengeLog) : ThresholdCCAReplay.history (erase log)=ThresholdCCAReplay.history log := by
  simp [ThresholdCCAReplay.history,ThresholdCCAReplay.table]

theorem open_law (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (j : Fin p.n)
    (secrets : Fin p.n → Word) (c d pk sk : Word) (bit : Bool) (log : Hybrid.ChallengeLog) :
    let O := PKE.ccaOracle b E false bit pk sk
    Adaptive.decrypt p b E j secrets c d O log (log.map Prod.fst) =
      Adaptive.decrypt p b E j secrets c d O [] (log.map Prod.fst) := by
  intro O
  unfold Adaptive.decrypt
  dsimp only
  rw [ThresholdCCAReplay.open_component b E bit pk sk _ d log]
  simp [Adaptive.targetDec,O]

noncomputable def handler {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk sks : Word) (secrets : Fin p.n → Word) (outer : Bool) (O : Host τ) :=
  Adaptive.route p j pk sks outer
    (fun L m d log u => (Adaptive.encrypt p b S E k j L pk m d O log u).map (fun r => (r.1,erase r.2.1,r.2.2)))
    (fun c d _ u => Adaptive.decrypt p b E j secrets c d O [] u)

theorem encrypt_law {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) (O : Host τ)
    (log : Hybrid.ChallengeLog) (u : τ) :
    (Adaptive.encrypt p b S E k j L pk m d O log u).map (fun r => (r.1,erase r.2.1,r.2.2)) =
    (Adaptive.encrypt p b S E k j L pk m d O (erase log) u).map (fun r => (r.1,erase r.2.1,r.2.2)) := by
  simp [Adaptive.encrypt,PMF.map_bind,PMF.map_comp,Function.comp_def,erase,List.map_map]

theorem step_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk sks : Word) (secrets : Fin p.n → Word) (outer bit : Bool) (vk sk : Word)
    (q : Fin 3 × Word) (s : Private × List Word) (hs : s.2=s.1.2.map Prod.fst) :
    let O := PKE.ccaOracle b E false bit vk sk
    (Adaptive.handler p b S E k j pk sks secrets outer O q s).map (fun r => (r.1,project r.2)) =
      handler p b S E k j pk sks secrets outer O q (project s) := by
  classical
  obtain ⟨⟨phase,log⟩,u⟩ := s
  dsimp only at hs
  subst u
  intro O
  unfold Adaptive.handler handler Adaptive.route
  dsimp only [project,ads]
  by_cases set : q.1=ThresholdDec.setupOp
  · simp only [set,ite_true]
    cases phase <;> cases hd : decodeSet q.2 <;> simp [project,PMF.pure_map]
    split <;> first | solve | simp [PMF.pure_map] | split <;> simp [PMF.pure_map]
  · simp only [set,ite_false]
    cases phase <;> simp only [PMF.pure_map,project]
    rename_i L
    by_cases en : q.1=ThresholdDec.encOp
    · simp only [en,ite_true]
      split
      · next a b' d eqn =>
          split
          · next legal =>
              have h := congrArg (PMF.map (fun r : Word × Hybrid.ChallengeLog × List Word =>
                (r.1,(Phase.active L,r.2.1),r.2.2)))
                (encrypt_law p b S E k j L pk (if outer then b' else a) d O log (log.map Prod.fst))
              simpa only [PMF.map_comp,Function.comp_def,project] using h
          · simp [PMF.pure_map]
      · simp [PMF.pure_map]
    · simp only [en,ite_false,ads]
      split
      · next c d eqn =>
          split
          · rw [open_law p b E j secrets c d vk sk bit log]
            simp [PMF.map_comp,Function.comp_def,project,O]
          · simp [PMF.pure_map]
      · simp [PMF.pure_map]

theorem transcript (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (pk sks : Word) (secrets : Fin p.n → Word) (outer bit : Bool) (A : Machine 3)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (domain : Adaptive.Domain p b S) (hc : PKE.Correct b E)
    (hk : (share p.n pk (j+1),secrets j)∈(PKE.keyGen b E).support) :
    let O := PKE.ccaOracle b E false bit (share p.n pk (j+1)) (secrets j)
    let hidden := GenericThresholdSig.SecurityTrace.hidden j secrets
    (A.runWith (Adaptive.handler p b S E k j pk sks hidden outer O)
      (ThresholdDec.paramsWord p) ((.fresh,[]),[])).map (fun r => (r.1,project r.2)) =
    A.runWith (handler p b S E k j pk sks hidden outer O) (ThresholdDec.paramsWord p) ((.fresh,[]),[]) := by
  intro O hidden
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ project (Adaptive.Valid p b E pk j)
  · intro q s hs a s' hy
    rw [Adaptive.step_equal p b S E k j pk sks secrets outer bit width domain hc hk q s hs] at hy
    exact Adaptive.ideal_keeps p b S E k j pk sks secrets outer bit width domain q s hs (a,s') hy
  · intro q s hs;exact step_law _ _ _ _ _ _ _ _ _ _ _ _ _ _ s hs.1
  · exact ⟨rfl,by simp [Hybrid.Witnessed],by intro _ h;cases h⟩

end Foundations.ThresholdCCAHistoryProjection
