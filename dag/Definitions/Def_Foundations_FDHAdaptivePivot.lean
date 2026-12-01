import Definitions.Def_Foundations_FDHAdaptiveCacheView
import CslibFrontier.Probability.PMF.EventBind

/-! # Planting an FDH challenge at a fresh adaptive public query
At the pivot the continuation receives the image of a uniform root. Its
public simulator knows only the image, including when an adversary later
requests a signature on the pivot message. The equality counts exactly
the histories in which the message remains unsigned. -/
namespace Foundations.FDHAdaptivePivot
open SigabaNeo Cslib ROM FDHROM FDHTargetEmbedding FDHAdaptiveCacheView
open FDHAdaptiveSlot

noncomputable def unsignedScore {α : Type} (m : Word) (accept : α → Bool) (r : α × State) : Bool :=
  accept r.1 && decide (m∉r.2.schemeLog)

theorem unsignedLaw {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m x : Word) (C : ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (s : State)
    (accept : α → Bool) (room : m.length≤h.maxInput) (fresh : s.table.lookup m=none) :
    (ProbOracleComp.runWith (simulated h allowed f) C (program s m x)).map (unsignedScore m accept) =
    (ProbOracleComp.runWith (handler h allowed f m (f x) []) C s).map (unsignedScore m accept) := by
  let score := unsignedScore m accept
  have see : ∀ a s t, Same s t → score (a,s)=score (a,t) := by
    intro a s t eq;simp [score,unsignedScore,eq.2.1]
  rw [continuation h allowed f C _ see _ _ (frontBack _ _ _ fresh)]
  have rep := ProbOracleComp.runWith_map_state _ _ (fun t => seeded t m x) (represent h allowed f m x room) C s
  rw [←rep,PMF.map_comp]
  let H := handler h allowed f m (f x) x
  let P := handler h allowed f m (f x) []
  change (ProbOracleComp.runWith H C s).map score=(ProbOracleComp.runWith P C s).map score
  have yes : ((ProbOracleComp.runWith H C s).map score) true=((ProbOracleComp.runWith P C s).map score) true := by
    rw [PMF.map_apply,PMF.map_apply]
    apply tsum_congr
    rintro ⟨a,t⟩
    by_cases win : score (a,t)=true
    · have clean : m∉t.schemeLog := by simpa [score,unsignedScore] using (Bool.and_eq_true_iff.mp win).2
      simp [win,(untilSigned h allowed f m x).run_apply C s a t clean,H,P]
    · simp [win]
  apply PMF.ext
  intro b
  cases b
  · have mass (d : PMF Bool) : d false+d true=1 := by
      simpa [tsum_fintype,Fintype.sum_bool,add_comm] using d.tsum_coe
    have left := mass ((ProbOracleComp.runWith H C s).map score)
    have right := mass ((ProbOracleComp.runWith P C s).map score)
    rw [yes] at left
    exact ENNReal.add_left_inj (PMF.apply_ne_top _ _ ) |>.mp (left.trans right.symm)
  · exact yes

theorem pivot {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m : Word) (k : Word → ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (s : State)
    (accept : α → Bool) (room : m.length≤h.maxInput) (fresh : s.table.lookup m=none) :
    (((simulated h allowed f (1,m) s).bind fun z =>
      ProbOracleComp.runWith (simulated h allowed f) (k z.1) z.2)).map (unsignedScore m accept) =
    (uniformWord h.outLen).bind fun x =>
      (ProbOracleComp.runWith (handler h allowed f m (f x) []) (k (f x)) (record true s m)).map
        (unsignedScore m accept) := by
  rw [←drawLaw,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  simpa [draw,isPublic,supply,room,fresh,Function.comp_def] using
    unsignedLaw h allowed f m x (k (f x)) (record true s m) accept room (by simpa [record] using fresh)
end Foundations.FDHAdaptivePivot
