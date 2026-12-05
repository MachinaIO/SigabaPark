import Definitions.Def_Foundations_ThresholdVESSDealerExtract

/-! The public DKG acceptance experiment invokes the existing public verifier
on the board and proof selected by the malicious dealer, preserving the full
oracle state and returning the verifier decision. -/
namespace Foundations.ThresholdVESSDealerExperiment
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSDealerSound ThresholdVESSDealerExtract
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (idx : Fin k → Fin N) (sk : Fin k → ZMod q)

noncomputable def game (w b n : ℕ) (h : ROM.Params) (A : Dealer (N:=N) (k:=k) (d:=d) H) :=
  (ProbOracleComp.runWith (fun p : FiatShamirROMSound.Port => hash h true p.2) A empty).bind fun z =>
    (ThresholdVESSPublicVerify.run H g pk x z.1.1 w b n h z.1.2 z.2).map (fun t => (z.1.1,t.1,t.2))

theorem failure (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q)
    (A : Dealer (N:=N) (k:=k) (d:=d) H) (Q : ℕ) (hq : A.IsQueryBounded Q)
    (nodes : Function.Injective (x ∘ idx)) (keys : ∀ j,pk (idx j)=sk j • g)
    (gen : Function.Bijective (fun a : ZMod q => a • g)) :
    (game H g pk x w b n h A).toOuterMeasure {z | z.2.1=true ∧ ¬explains H g pk x z.1 (extract H g x idx sk z.1)}≤
      (Q+1:ℕ)*(1/2^h.outLen) := by
  let project := fun (z : ((Bd (N:=N) (k:=k) (d:=d) H × Word) × Word) × ROM.State) =>
    let board := z.1.1.1
    let proof := z.1.1.2
    let fs := decodeTuple 2 proof
    let salt := fs.getD 0 []
    let raw := fs.getD 1 []
    let c := ThresholdVESSSaltedROM.challenge q z.1.2
    let yes := decide (salt.length=n ∧ (ThresholdVESSPublicVerify.address H g pk x board w b proof).length≤h.maxInput ∧
      proof=ThresholdVESSProgrammedProof.reply salt raw ∧ raw=ThresholdVESSSimLaw.output H g pk x board w b c
        (ThresholdVESSSimLaw.transcript H g pk x board c (ThresholdVESSSaltedChecker.coins b raw)))
    (board,yes,z.2)
  have eq : game H g pk x w b n h A=(experiment H g pk x w b h A).map project := by
    unfold game experiment client
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext z
    simp only [ThresholdVESSPublicVerify.run,PMF.map_comp]
    rfl
  rw [eq,PMF.toOuterMeasure_map_apply]
  apply le_trans _ (extraction H g pk x idx sk w b n h hw hg bits A Q hq nodes keys gen)
  apply MeasureTheory.OuterMeasure.mono
  intro z yes
  exact ⟨yes.2,of_decide_eq_true yes.1⟩
end Foundations.ThresholdVESSDealerExperiment
