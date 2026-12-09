import Definitions.Def_Foundations_ThresholdGapRoster

/-! The output probability partitions over the final exposed roster. The sum
includes only sets with cardinality strictly below the decryption threshold. -/
namespace Foundations.ThresholdGapRosterSum
open Cslib ThresholdGapRoster
variable {N : ℕ} {C D W : Type} [DecidableEq D]

theorem support {α : Type} (t : ℕ) (L : Finset (Fin N)) (tag : D) (bad : W) (op : Q N C D → PMF W)
    (A : Program N C D W α) (s : Finset (Fin N)) (hs : s.card<t) :
    ∀ z∈(ProbOracleComp.runWith (oracle t L tag bad op) A s).support,z.2.card<t := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a => simpa [ProbOracleComp.runWith_pure] using hs
  | sample_bind k f ih =>
    rw [ProbOracleComp.runWith_sample_bind]
    intro z hz
    obtain ⟨a,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact ih a s hs z h
  | query_bind u f ih =>
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    intro z hz
    obtain ⟨⟨a,r⟩,hr,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    have h := bounded t L tag u s hs
    by_cases ok : legal t L tag u s
    · simp only [oracle,ok,if_true,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,eq⟩ := hr
      have e : ledger t L tag u s=r := congrArg Prod.snd eq
      exact ih a r (e ▸ h) z hz
    · simp [oracle,ok] at hr
      exact ih a r (by simpa [hr] using h) z hz

def sets (N t : ℕ) := Finset.univ.filter (fun J : Finset (Fin N) => J.card<t)

theorem partition (μ : PMF (Bool × Finset (Fin N))) (t : ℕ) (h : ∀ z∈μ.support,z.2.card<t) :
    (μ.map Prod.fst true).toReal=∑ J∈sets N t,((μ.map (observe J)) true).toReal := by
  classical
  have e (J : Finset (Fin N)) : (μ.map (observe J)) true=μ (true,J) := by
    rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,←PMF.toOuterMeasure_apply_singleton]
    congr 1
    ext z
    simp [Set.preimage,observe,Prod.ext_iff]
  simp only [e]
  rw [←ENNReal.toReal_sum (fun i _ => μ.apply_ne_top _)]
  congr 1
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  simp [sets,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro J _
  by_cases small : J.card<t
  · simp [small]
  · have out : (true,J)∉μ.support := fun hr => small (h _ hr)
    simp [small,(PMF.apply_eq_zero_iff ..).mpr out]

end Foundations.ThresholdGapRosterSum
