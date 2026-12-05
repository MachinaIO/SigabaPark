import Definitions.Def_Foundations_MerkleSlotKeys
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Enforcing the distinct-index budget of a Merkle reduction

Boneh–Shoup Definition 14.6, p. 597. Repeated certifications of the same
child need the same deterministic signature. Cache the first response at
each index, so the external signing oracle sees at most one request per index.
On conflicting reuse this wrapper returns its cached signature. The separate
consistency theorem identifies the traces where this agrees with fresh signing. -/
namespace Foundations.MerkleIndexCache
open Cslib MerkleSlotSimulation
variable {I W C α : Type} [DecidableEq I]
abbrev Cache (I W C : Type) := List (I × W × C)

def cached (A : ProbOracleComp (Indexed I W C) α) (t : Cache I W C) :
    ProbOracleComp (Indexed I W C) (α × Cache I W C) :=
  match A with
  | .pure a => pure (a,t)
  | .liftBind (.inl n) k => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => cached (k i) t
  | .liftBind (.inr q) k =>
    match t.lookup q.1 with
    | some (_,c) => cached (k c) t
    | none => ProbOracleComp.query q >>= fun c => cached (k c) ((q.1,q.2,c)::t)

noncomputable def logged (sign : I → W → C) (q : I × W) (log : List I) :=
  PMF.pure (sign q.1 q.2,q.1::log)

def next (sign : I → W → C) (q : I × W) (t : Cache I W C) :=
  match t.lookup q.1 with
  | some (_,c) => (c,t)
  | none => (sign q.1 q.2,(q.1,q.2,sign q.1 q.2)::t)

noncomputable def model (sign : I → W → C) (q : I × W) (t : Cache I W C) := PMF.pure (next sign q t)

theorem execution (sign : I → W → C) (A : ProbOracleComp (Indexed I W C) α) (t : Cache I W C) :
    ProbOracleComp.runWith (logged sign) (cached A t) (t.map Prod.fst) =
      (ProbOracleComp.runWith (model sign) A t).map (fun z => (z,z.2.map Prod.fst)) := by
  induction A using ProbOracleComp.induction generalizing t with
  | pure a =>
    rw [show cached (pure a) t = pure (a,t) from cached.eq_1 ..]
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) _ = _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro i _; exact ih i t
  | query_bind q cont ih =>
    conv_lhs => rw [show (ProbOracleComp.query q >>= cont) = PFunctor.FreeM.liftBind (Sum.inr q) cont from rfl,cached]
    cases h : t.lookup q.1 with
    | some v => simp [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,model,next,h,ih]
    | none =>
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,logged,model,next,h,PMF.pure_bind]
      exact ih _ _

theorem distinct [Fintype I] (sign : I → W → C) (A : ProbOracleComp (Indexed I W C) α)
    (z : (α × Cache I W C) × List I) (h : z ∈ (ProbOracleComp.runWith (logged sign) (cached A []) []).support) :
    z.2.Nodup ∧ z.2.length ≤ Fintype.card I := by
  classical
  rw [show ([] : List I) = ([] : Cache I W C).map Prod.fst from rfl,execution] at h
  obtain ⟨⟨a,t⟩,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  have hn : (t.map Prod.fst).Nodup := by
    apply ProbOracleComp.runWith_invariant (model sign) (fun l => (l.map Prod.fst).Nodup) _ A [] (by simp) a t ha
    intro q l hl c u hu
    simp only [model,PMF.mem_support_pure_iff] at hu
    cases hq : l.lookup q.1 with
    | some v => simp [next,hq] at hu; simpa [hu.2] using hl
    | none =>
      have hh : q.1 ∉ l.map Prod.fst := by
        intro ht
        obtain ⟨⟨i,w,s⟩,hi,he⟩ := List.mem_map.mp ht
        simp at he; subst i
        simpa using (List.lookup_eq_none_iff.mp hq (q.1,w,s) hi)
      simp [next,hq] at hu
      simpa [hu.2] using (List.nodup_cons.mpr ⟨hh,hl⟩)
  exact ⟨hn,by simpa using hn.length_le_card⟩

/-- This condition constrains requests along actual continuations, including
every outcome of every private random choice. -/
def consistent (sign : I → W → C) : ProbOracleComp (Indexed I W C) α → Cache I W C → Prop
  | .pure _,_ => True
  | .liftBind (.inl _) k,t => ∀ i, consistent sign (k i) t
  | .liftBind (.inr q) k,t =>
    (∀ v, t.lookup q.1 = some v → v = (q.2,sign q.1 q.2)) ∧
    consistent sign (k (sign q.1 q.2)) (next sign q t).2

theorem transparent (sign : I → W → C) (A : ProbOracleComp (Indexed I W C) α) (t : Cache I W C)
    (h : consistent sign A t) :
    (ProbOracleComp.runWith (model sign) A t).map Prod.fst =
      (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (sign q.1 q.2,s)) A ()).map Prod.fst := by
  induction A using ProbOracleComp.induction generalizing t with
  | pure => simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro i _; exact ih i t (h i)
  | query_bind q cont ih =>
    change (∀ v, t.lookup q.1 = some v → _) ∧ _ at h
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,model,PMF.pure_bind]
    have hh : (next sign q t).1 = sign q.1 q.2 := by
      cases hl : t.lookup q.1 with
      | none => simp [next,hl]
      | some v => simpa [next,hl] using congrArg Prod.snd (h.1 v hl)
    rw [hh]
    exact ih _ _ h.2

end Foundations.MerkleIndexCache
