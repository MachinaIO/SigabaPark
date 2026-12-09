import Definitions.Def_Foundations_FSForgeExtraction

/-! # Fiat–Shamir against repeated-verifier identification in the ROM
Each fresh hash request starts a verifier session with the commitment recovered from
the framed hash point. At the end the adversary names a session and one response. The
verifier checks against its own saved commitment and uniformly sampled challenge.
Signing queries consume honest eavesdropped conversations. No extractor or simulator
is used in this reduction. -/
namespace Foundations.FSIdentificationReplay
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMSigning
open FSSignatureReplay FSReplayBridge FSClockedReplay FSForgeExtraction Probability OracleComp
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open scoped ENNReal

noncomputable def commitment (w : Word) := (decodeTuple 2 w).getD 1 []
theorem commitment_coordinate (m t : Word) : commitment (coordinate m t)=t := by
  simp [commitment,coordinate,show decodeTuple 2 (encodeTuple [m,t])=[m,t] from decodeTuple_encodeTuple [m,t]]

variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)

open Classical in
noncomputable def accepts (answers : List (Challenge p)) (queries : List Word)
    (position : Option ℕ) (z : Word) : Bool :=
  match position with
  | none => false
  | some j =>
    match queries[j]?, answers[j]? with
    | some point,some c => decide (Accepting p I y (commitment point) (List.ofFn c) z)
    | _,_ => false

noncomputable def identify {Coins : Type} (first : PMF Coins) (A : Coins → Client p)
    (samples : Coins → List (Sample p)) (Q : ℕ) := first.bind fun s =>
  (Probability.PMF.uniformOfFintype (Fin (Q+1) → Challenge p)).map fun answers =>
    let run := runWithAnswers (Classical.arbitrary (Challenge p))
      (program (signer ps p) (check ps p I y) (A s) (samples s)) (List.ofFn answers)
    accepts p I y (List.ofFn answers) run.2 run.1.1 run.1.2.response

theorem named {Coins : Type} (first : PMF Coins) (A : Coins → Client p)
    (samples : Coins → List (Sample p)) (Q : ℕ)
    (count : ∀ s, IsCostBounded Crypto.Protocols.ROMSignature.hashCost (A s) Q) :
    signatureGame ps p I y first A samples true ≤ identify ps p I y first A samples Q true := by
  classical
  rw [← success_eq]
  apply Probability.PMF.bind_apply_mono_on_support
  intro s _
  let σ := signer ps p
  let κ := check ps p I y
  let defC := Classical.arbitrary (Challenge p)
  have bound := isQueryBounded_program σ κ (count s) (samples s)
  rw [run_interpret_countingUniform_eq defC _ bound]
  simp only [PMF.map_comp,Function.comp_def,← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind]
  apply Probability.PMF.bind_apply_mono_on_support
  intro ans _
  have len := bound.length_runWithAnswers_le defC (List.ofFn ans)
  generalize eq : runWithAnswers defC (program σ κ (A s) (samples s)) (List.ofFn ans) = run at len ⊢
  obtain ⟨⟨pos,o⟩,qs⟩ := run
  obtain ⟨hw,hit⟩ := runWithAnswers_program defC σ κ (rejects ps p I y) (A s) (samples s) (List.ofFn ans) eq
  by_cases win : o.won=true
  · obtain ⟨j,rfl⟩ := Option.isSome_iff_exists.mp (hw win)
    obtain ⟨hq,ha,ok⟩ := hit j rfl
    have hj : j < qs.length := (List.getElem?_eq_some_iff.mp hq).1
    have hval : j < (List.ofFn ans).length := by simpa using lt_of_lt_of_le hj len
    have ea : (List.ofFn ans)[j]? = some o.challenge := by
      rw [List.getElem?_eq_getElem hval]
      rw [List.getD_eq_getElem _ _ hval] at ha
      exact congrArg some ha
    have acc : accepts p I y (List.ofFn ans) qs (some j) o.response=true := by
      simp only [κ,check,decide_eq_true_eq] at ok
      unfold accepts
      dsimp only
      rw [hq,ea]
      change decide (Accepting p I y (commitment (coordinate o.message o.commitment)) (List.ofFn o.challenge) o.response)=true
      rw [commitment_coordinate]
      exact decide_eq_true ok.2
    change (PMF.pure o.won) true ≤ (PMF.pure (accepts p I y _ qs _ o.response)) true
    rw [win,acc]
  · change (PMF.pure o.won) true ≤ _
    simp [Bool.eq_false_iff.mpr win,PMF.pure_apply]

noncomputable def attack (cap : ℕ) (A : Machine 2) (D : PMF (Sample p)) :=
  identify ps p I y (seeds p A (bank p A D))
    (fun s => client p cap A (FSClockedReplay.input ps y) s.1) Prod.snd A.time

theorem fresh (cap : ℕ) (A : Machine 2) (D : PMF (Sample p)) :
    freshGame ps p I y cap A D true ≤ attack ps p I y cap A D true := by
  rw [← fresh_eq,native_eq]
  exact named ps p I y _ _ _ _ (fun _ => FSClockedReplay.budget ..)

/-- Attack Game 13.1 in the stable ROM reduces to a clock-plus-one-session
identification experiment with honest eavesdropping. The additive programming loss
is k Q δ for k signing calls and Q total calls. -/
theorem stable (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
    (sk : R.X × R.Y → Word) (kg : KeyLaw ⟨cap,p.chalLen⟩ ps J K sk)
    (sign : SignLaw p I ⟨cap,p.chalLen⟩ ps J K sk) (valid : ∀ xy ∈ K.support, R.rel xy.1 xy.2)
    (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ xy ∈ K.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ cap)
    (ver : ∀ xy ∈ K.support, VerifyLaw ps p I xy.2 cap J) (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ K.support, (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)).IsQueryBounded Q)
    (signs : ∀ xy ∈ K.support, IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k) :
    (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A).toOuterMeasure {o | Signature.Wins ps o} ≤
      (K.bind fun xy => attack ps p I xy.2 cap A (honest p I xy.1 xy.2)) true + k*(Q*δ) := by
  apply (FSEavesdropSigning.stable_hybrid p I _ ps J K sk kg sign valid rfl δ unpred fits A Q k total signs
    {o | Signature.Wins ps o}).trans
  apply add_le_add _ le_rfl
  unfold FSEavesdropSigning.game
  rw [PMF.toOuterMeasure_bind_apply,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro xy
  by_cases mem : xy ∈ K.support
  · apply mul_le_mul' le_rfl
    rw [← honest_law p I xy.1 xy.2]
    exact (fixed ps p I xy.2 cap J _ A (ver xy mem)).trans (fresh ps p I xy.2 cap A _)
  · simp [(PMF.apply_eq_zero_iff _ _).mpr mem]

end Foundations.FSIdentificationReplay
