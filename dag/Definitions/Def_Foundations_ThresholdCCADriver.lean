import Definitions.Def_Foundations_ThresholdCCAOpeningRound
import Definitions.Def_Foundations_ThresholdForwardMachine

/-! # Compiled five-port simulator of the adaptive CCA session -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo Cslib Turing EtMR MRoutine GenericThresholdDecC ThresholdCCASession
open GenericThresholdSig (Word)
variable (D : ThresholdCCAPorts.Data)

noncomputable def clocks := ∑ o,(D.ports o).time
noncomputable def machine (A : Machine 3) (V : ℕ) : Machine 2 :=
  ThresholdForwardMachine.machine D.ports A (ThresholdDec.paramsWord D.p) V 1 D.clocks D.replyWidth

private theorem answer_width (q s : Word) : (ThresholdDecisionPort.answer q s).length≤1 := by
  cases s with
  | nil => simp [ThresholdDecisionPort.answer]
  | cons b s => cases b <;> simp [ThresholdDecisionPort.answer]

noncomputable def init {τ : Type} (q : Word) (s : Session × τ) := PMF.pure (D.initial q,s.2)
noncomputable def finish {τ : Type} (q : Word) (s : Session × τ) := PMF.pure (ThresholdDecisionPort.answer q (encode s.1),s)

theorem run {τ : Type} (O : Adaptive.Host τ) (A : Machine 3) (V : ℕ) (f : D.Fits)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp D.p) D.sharing (ThresholdDec.IsMsg D.p) D.k)
    (encAns : ∀ q u y,y∈(O (PKE.encOp,q) u).support → y.1.length≤PKE.cost D.cipher)
    (decAns : ∀ q u y,y∈(O (PKE.decOp,q) u).support → y.1.length≤PKE.cost D.cipher+1)
    (ht : (ThresholdOracleDriver.driver A (ThresholdDec.paramsWord D.p) V 1).time≤D.T)
    (x : Word) (hx : x.length≤V) (u : τ) :
    (D.machine A V).runWith O x u =
      (A.runWith (D.handler O) (ThresholdDec.paramsWord D.p) (D.initial x,u)).map
        (fun r => (ThresholdDecisionPort.answer r.1 (encode r.2.1),r.2.2)) := by
  have enough := f.enough;unfold allocation at enough
  have bounds := D.round O f width encAns decAns
  have main := ThresholdForwardMachine.run D.ports A (ThresholdDec.paramsWord D.p) V 1 D.clocks D.replyWidth O encode
    D.Valid D.init (D.handler O) finish
    (by intro q s r hr;rw [finish,PMF.mem_support_pure_iff] at hr;subst r;exact answer_width ..)
    (fun o => Finset.single_le_sum (fun i _ => Nat.zero_le (D.ports i).time) (Finset.mem_univ o))
    (by
      intro o q s hq hs
      have len := hq.trans ht
      have sz := D.state_bound s hs
      fin_cases o
      · exact (bounds 0 q s hs len).1
      · exact (bounds 1 q s hs len).1
      · exact (bounds 2 q s hs len).1
      · change Relay.FwdRuns O (D.ports 3) _ (fun u => (finish q (s,u)).map _)
        simpa only [finish,PMF.pure_map] using D.finish_law O q s len (by omega) (by omega)
      · change Relay.FwdRuns O (D.ports 4) _ (fun u => (((D.init q (s,u)).map (fun t => ([],t))).map _))
        simpa only [init,PMF.pure_map] using D.init_law O q s len (by omega) (by omega))
    (by
      intro o q s u hq hs r hr
      have len := hq.trans ht
      fin_cases o
      · exact (bounds 0 q s hs len).2 u r hr
      · exact (bounds 1 q s hs len).2 u r hr
      · exact (bounds 2 q s hs len).2 u r hr
      · change r∈(finish q (s,u)).support at hr
        rw [finish,PMF.mem_support_pure_iff] at hr;subst r
        exact ⟨hs,(answer_width ..).trans (by unfold replyWidth;omega)⟩
      · have he : ThresholdOracleDriver.oracle D.init (D.handler O) finish (4,q) (s,u) = PMF.pure ([],D.initial q,u) := PMF.pure_map ..
        change r∈(ThresholdOracleDriver.oracle D.init (D.handler O) finish (4,q) (s,u)).support at hr
        rw [he,PMF.mem_support_pure_iff] at hr;subst r;exact ⟨D.initial_valid f q len,Nat.zero_le _⟩)
    ((D.pk [],.aborted,[]) : Session) (D.blank_valid f) rfl x hx u
  rw [machine,main]
  simp [init,finish,PMF.pure_bind,PMF.map_bind,PMF.pure_map]
  exact PMF.bind_pure_comp ..

end Foundations.ThresholdCCAPorts.Data
