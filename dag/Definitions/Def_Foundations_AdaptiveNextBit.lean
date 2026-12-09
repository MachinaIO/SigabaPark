import Definitions.Def_Foundations_NextBitHybrid
import Definitions.Def_Foundations_StreamCipher_Reduction

/-! The uniform branch of Boneh–Shoup Theorem 3.4, with the adaptive index,
malformed queries and default index of the Foundations prediction game. -/
namespace Foundations.AdaptiveNextBit
open SigabaNeo Cslib Cslib.Crypto.PRG Cslib.Probability.PMF

abbrev P := ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)
noncomputable def emptyO (_ : Fin 1 × List Bool) (_ : Unit) : PMF (List Bool × Unit) := PMF.pure ([],())
noncomputable def contWord (c : P) := (ProbOracleComp.runWith emptyO c ()).map Prod.fst

theorem used (p : Foundations.PRG.Params) (w : List Bool) (c : P) (i : ℕ) :
    ProbOracleComp.runWith (Foundations.PRG.predOracle p w) c (some i) =
      (contWord c).map (fun v => (v,some i)) := by
  have e := OneShot.runWith_relabel emptyO (Foundations.PRG.predOracle p w)
    (fun _ => some i) (by intro q s; simp [Foundations.PRG.predOracle,emptyO]) c ()
  rw [e,contWord,PMF.map_comp]
  rfl

noncomputable def bitWin (w : List Bool) (x : List Bool × Option ℕ) :=
  @decide (Foundations.PRG.predWins w x) (Classical.propDecidable _)

theorem bitWin_eq {n : ℕ} (y : Fin n → Bool) (i : Fin n) (w : List Bool) (st : Option ℕ)
    (hs : st.getD 0=i.val) :
    bitWin (List.ofFn y) (w,st) = decide (decide (w=[true]) = y i) := by
  classical
  apply Bool.decide_congr
  simp only [Foundations.PRG.predWins,hs,List.getD_eq_getElem _ _ (show i.val < (List.ofFn y).length by simp),
    List.getElem_ofFn]
  cases y i <;> by_cases hw : w=[true] <;> simp [hw]

theorem fixed_fair {n : ℕ} (i : Fin n) (K : List Bool → PMF (List Bool)) (st : Option ℕ)
    (hs : st.getD 0=i.val) :
    ((uniformOfFintype (Fin n → Bool)).bind (fun y =>
        (K ((List.ofFn y).take i.val)).map (fun w => bitWin (List.ofFn y) (w,st)))) true = 2⁻¹ := by
  let D := fun x : Fin i.val → Bool => (K (List.ofFn x)).map (fun w => decide (w=[true]))
  have eq : (uniformOfFintype (Fin n → Bool)).bind (fun y =>
        (K ((List.ofFn y).take i.val)).map (fun w => bitWin (List.ofFn y) (w,st))) =
      Generator.idealExperiment (predictionTest i D) := by
    unfold Generator.idealExperiment predictionTest
    congr 1
    funext y
    have et : (List.ofFn y).take i.val = List.ofFn (Fin.take i i.isLt.le y) := by
      apply List.ext_getElem
      · simp [i.isLt.le]
      · intro j h₁ h₂; simp [Fin.take]
    rw [et]
    simp only [D,PMF.map_comp]
    congr 1
    funext w
    exact bitWin_eq y i w st hs
  rw [eq,Generator.idealExperiment_predictionTest_apply_true]

noncomputable def uniformGame (p : Foundations.PRG.Params) (c : P) :=
  (uniformOfFintype (Fin p.outLen → Bool)).bind (fun y =>
    (ProbOracleComp.runWith (Foundations.PRG.predOracle p (List.ofFn y)) c none).map (bitWin (List.ofFn y)))

theorem fair (p : Foundations.PRG.Params) (hl : 0<p.outLen) (c : P) :
    uniformGame p c true = 2⁻¹ := by
  induction c using ProbOracleComp.induction with
  | pure a =>
    have H := fixed_fair (⟨0,hl⟩ : Fin p.outLen) (fun _ => PMF.pure a) none rfl
    simpa [uniformGame] using H
  | sample_bind n k ih =>
    unfold uniformGame
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    rw [PMF.bind_comm]
    exact bind_apply_of_forall _ ih
  | query_bind q k ih =>
    by_cases hv : q.2=unary q.2.length ∧ q.2.length<p.outLen
    · let i : Fin p.outLen := ⟨q.2.length,hv.2⟩
      have H := fixed_fair i (fun w => contWord (k w)) (some i.val) rfl
      have ans (w : List Bool) : Foundations.PRG.predOracle p w q none = PMF.pure (w.take i.val,some i.val) := by
        unfold Foundations.PRG.predOracle; rw [if_pos hv]
      unfold uniformGame
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ans,PMF.pure_bind,
        used,PMF.map_comp,Function.comp_def]
      exact H
    · have ans (w : List Bool) : Foundations.PRG.predOracle p w q none = PMF.pure ([],none) := by
        unfold Foundations.PRG.predOracle; rw [if_neg hv]
      simpa only [uniformGame,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ans,PMF.pure_bind] using ih []
end Foundations.AdaptiveNextBit
