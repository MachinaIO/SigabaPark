import Definitions.Def_Foundations_SaltedProduct
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing

/-! # Covering an arbitrary randomized online inverter by an adaptive query plan
Private samples are fixed on every response branch. The resulting plan faithfully
replays each external query, then queries the proposed preimage at the challenge
salt. Padding uses the same verification probe once the inverter has halted. -/
namespace Foundations.SaltedTrace
open Cslib Cslib.Probability.PMF SaltedPreprocessingROM SaltedAdviceAmplification
variable {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

abbrev Tree (D S Y : Type) := OracleComp (fun _ : D × S => Y) D

def evalTree (H : D × S → Y) : Tree D S Y → D
  | .pure x => x
  | .liftBind q k => evalTree H (k (H q))

theorem eval_tree_law (H : D × S → Y) (p : Tree D S Y) :
    OracleComp.interpret (fun q => PMF.pure (H q)) p = PMF.pure (evalTree H p) := by
  induction p with
  | pure a => rfl
  | liftBind q k ih => exact (PMF.pure_bind _ _).trans (ih (H q))

def nextQuery (s : S) : Tree D S Y → List Y → D × S
  | .pure x,_ => (x,s)
  | .liftBind q _,[] => q
  | .liftBind _ k,v::vs => nextQuery s (k v) vs

def adapt (s : S) (p : Tree D S Y) : Plan D S Y := fun hist => nextQuery s p hist.reverse

private theorem suffix (next : Plan D S Y) (H : D × S → Y) (past more : List Y) (T : ℕ) :
    eager next H (more++past) T = eager (fun h => next (h++past)) H more T := by
  induction T generalizing more with
  | zero => rfl
  | succ t ih => simp only [eager,List.cons_append,← ih]

theorem probe_output (p : Tree D S Y) (s : S) (H : D × S → Y) (Q : ℕ) (hq : p.IsQueryBounded Q) :
    ((evalTree H p,s),H (evalTree H p,s)) ∈ eager (adapt s p) H [] (Q+1) := by
  induction p generalizing Q with
  | pure x => exact List.mem_cons_self
  | liftBind q k ih =>
    have ⟨hpos,hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    cases Q with
    | zero => contradiction
    | succ t =>
      apply List.mem_cons_of_mem
      change ((evalTree H (k (H q)),s),H (evalTree H (k (H q)),s)) ∈
        eager (adapt s (.liftBind q k)) H ([]++[H q]) (t+1)
      rw [suffix]
      have step (hist : List Y) : adapt s (.liftBind q k) (hist++[H q]) = adapt s (k (H q)) hist := by
        simp only [adapt,List.reverse_append,List.reverse_singleton,List.singleton_append]; rfl
      rw [funext step]
      exact ih _ t (hk (H q))

noncomputable def profiles (P : Y → S → Online D S Y) :=
  pi fun j : Y × S => ProbOracleComp.coinLaw (P j.1 j.2)

noncomputable def plans (P : Y → S → Online D S Y) : PMF (Y → S → Plan D S Y) :=
  (profiles P).map fun ρ y s => adapt s (ProbOracleComp.fixCoins (P y s) (ρ (y,s)))

theorem cover (P : Y → S → Online D S Y) (Q : ℕ) (budget : ∀ y s, (P y s).IsQueryBounded Q)
    (H : D × S → Y) :
    SaltedAdviceAmplification.trial H P true ≤ ((plans P).bind fun next => visible next (Q+1) H) true := by
  classical
  unfold SaltedAdviceAmplification.trial plans visible
  rw [← uniformOfFintype_prod D S]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm (uniformOfFintype D) (uniformOfFintype S)]
  rw [PMF.bind_comm (profiles P) (uniformOfFintype S)]
  apply bind_apply_mono_on_support
  intro s _
  simp only [PMF.map]
  rw [PMF.bind_comm (profiles P) (uniformOfFintype D)]
  apply bind_apply_mono_on_support
  intro x _
  let y := H (x,s)
  have marginal : (profiles P).map (fun ρ => ρ (y,s)) = ProbOracleComp.coinLaw (P y s) :=
    pi_map_eval _ _
  rw [← ProbOracleComp.bind_interpret_fixCoins (P y s) H,← marginal,PMF.bind_map,PMF.bind_bind]
  apply bind_apply_mono_on_support
  intro ρ _
  let p := ProbOracleComp.fixCoins (P y s) (ρ (y,s))
  have mem := probe_output p s H Q (ProbOracleComp.isQueryBounded_fixCoins (budget y s) _)
  simp only [Function.comp_def,eval_tree_law,PMF.pure_bind]
  by_cases hw : H (evalTree H p,s)=y
  · have win := (matched_iff s y _).mpr ⟨_,hw ▸ mem⟩
    simp only [p] at win hw
    simp [y,win,hw,p] at *
  · simp [p] at hw
    simp [y,p,hw] at *

end Foundations.SaltedTrace
