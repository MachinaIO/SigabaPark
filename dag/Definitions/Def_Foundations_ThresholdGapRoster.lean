import Definitions.Def_Foundations_ThresholdGapSingleHost
import CslibFrontier.Probability.Product

/-! Single-challenge reserved-AD openings in Game 22.11. Guess the final
set of exposed servers. Only on-tag calls to those servers need their keys;
off-tag calls remain unrestricted. Incorrect guesses contribute zero even
when all subsequent queries depend on the answer to the first missed call. -/
namespace Foundations.ThresholdGapRoster
open Cslib
variable {N : ℕ} {C D W : Type} [DecidableEq D]
abbrev Q (N : ℕ) (C D : Type) := Fin N × C × D
abbrev Program (N : ℕ) (C D W A : Type) := ProbOracleComp (fun _ : Q N C D => W) A
def ledger (t : ℕ) (L : Finset (Fin N)) (tag : D) (z : Q N C D) (s : Finset (Fin N)) :=
  if z.1 ∉ L ∧ z.2.2=tag ∧ (insert z.1 s).card<t then insert z.1 s else s

def legal (t : ℕ) (L : Finset (Fin N)) (tag : D) (z : Q N C D) (s : Finset (Fin N)) :=
  z.1 ∉ L ∧ (z.2.2≠tag ∨ (insert z.1 s).card<t)

open Classical in
noncomputable def oracle (t : ℕ) (L : Finset (Fin N)) (tag : D) (bad : W)
    (openAt : Q N C D → PMF W) (z : Q N C D) (s : Finset (Fin N)) :=
  let next := ledger t L tag z s
  if legal t L tag z s then (openAt z).map fun w => (w,next) else PMF.pure (bad,next)

noncomputable def restricted (J : Finset (Fin N)) (tag : D) (bad : W) (openAt : Q N C D → PMF W) (z : Q N C D) :=
  if z.2.2=tag ∧ z.1∉J then PMF.pure bad else openAt z

def observe (J : Finset (Fin N)) (z : Bool × Finset (Fin N)) := z.1 && decide (z.2=J)

theorem grows (t : ℕ) (L : Finset (Fin N)) (tag : D) (z : Q N C D) (s : Finset (Fin N)) :
    s⊆ledger t L tag z s := by unfold ledger;split <;> simp

theorem bounded (t : ℕ) (L : Finset (Fin N)) (tag : D) (z : Q N C D) (s : Finset (Fin N)) (h : s.card<t) :
    (ledger t L tag z s).card<t := by unfold ledger;split <;> simp_all

theorem miss (J L : Finset (Fin N)) (t : ℕ) (tag : D) (bad : W) (op : Q N C D → PMF W)
    (A : Program N C D W Bool) (s : Finset (Fin N)) (h : ¬s⊆J) :
    (ProbOracleComp.runWith (oracle t L tag bad op) A s).map (observe J)=PMF.pure false := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure b => simp [ProbOracleComp.runWith_pure,observe,show s≠J by intro e;subst J;exact h le_rfl]
  | sample_bind k f ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih _ s h,PMF.bind_const]
  | query_bind z f ih =>
    have hn : ¬ledger t L tag z s⊆J := fun sub => h ((grows t L tag z s).trans sub)
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    by_cases ok : legal t L tag z s
    · simp [oracle,ok,PMF.bind_map,Function.comp_def,ih _ _ hn]
    · simp [oracle,ok,ih _ _ hn]

theorem slice (J L : Finset (Fin N)) (t : ℕ) (tag : D) (bad : W) (op : Q N C D → PMF W)
    (A : Program N C D W Bool) (s : Finset (Fin N)) :
    (ProbOracleComp.runWith (oracle t L tag bad op) A s).map (observe J)=
      (ProbOracleComp.runWith (oracle t L tag bad (restricted J tag bad op)) A s).map (observe J) := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | sample_bind k f ih => simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind z f ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    by_cases ok : legal t L tag z s
    · by_cases cut : z.2.2=tag ∧ z.1∉J
      · have grow : ledger t L tag z s=insert z.1 s := by
          have small := ok.2.resolve_left (not_not_intro cut.1)
          simp [ledger,ok.1,cut.1,small]
        have hn : ¬ledger t L tag z s⊆J := fun sub => cut.2 (sub (grow ▸ Finset.mem_insert_self _ _))
        simp [oracle,ok,restricted,cut,PMF.bind_map,Function.comp_def,miss J L t tag bad _ _ _ hn]
      · simp [oracle,ok,restricted,cut,PMF.bind_map,Function.comp_def,ih]
    · simp [oracle,ok,ih]

end Foundations.ThresholdGapRoster
