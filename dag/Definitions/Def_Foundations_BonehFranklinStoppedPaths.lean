import Definitions.Def_Foundations_BonehFranklinIndexPrivacy

/-! # Continuing the Boneh–Franklin experiment after an abort
The master-free simulator can return a dummy answer on a failed guess.
In the reference experiment the same path can instead receive an honest
answer and continue adaptively. The entire subdistribution of transcripts
ending without an abort is unchanged, including the adversary's output.
-/
namespace Foundations.BonehFranklin.StoppedPaths
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
abbrev Port := Fin 3 × Word
abbrev Handler (P : CP) := Port → IndexedSimulator.State P → PMF (Word × IndexedSimulator.State P)

def mark (P : CP) (s : IndexedSimulator.State P) := {s with stopped:=true}

/-- At the first abort the alternate handler receives both the current
query and the simulator's cache after the lookup that triggered the abort. -/
noncomputable def continueWith (P : CP) (base fallback : Handler P) : Handler P := fun q s =>
  (base q s).bind fun r => if r.2.stopped then
    (fallback q r.2).map (Prod.map id (mark P)) else PMF.pure r

private theorem inactive {P : CP} (o : Handler P)
    (closed : ∀ q s, s.stopped=true → ∀ r ∈ (o q s).support, r.2.stopped=true)
    {α : Type} (prog : ProbOracleComp (fun _ : Port => Word) α) (s : IndexedSimulator.State P)
    (dead : s.stopped=true) (z : α × IndexedSimulator.State P) (live : z.2.stopped=false) :
    ProbOracleComp.runWith o prog s z=0 := by
  apply (PMF.apply_eq_zero_iff ..).mpr
  intro hz
  have h := ProbOracleComp.runWith_invariant o (fun t => t.stopped=true) (fun q t h w u hu => closed q t h (w,u) hu) prog s dead z.1 z.2 hz
  simp [live] at h

theorem paths (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (idx : ℕ) (b : Bool) (fallback : Handler P) {α : Type}
    (prog : ProbOracleComp (fun _ : Port => Word) α) (s : IndexedSimulator.State P)
    (z : α × IndexedSimulator.State P) (live : z.2.stopped=false) :
    ProbOracleComp.runWith (continueWith P (oracle P p C d idx b) fallback) prog s z =
      ProbOracleComp.runWith (oracle P p C d idx b) prog s z := by
  let o := oracle P p C d idx b
  let f := continueWith P o fallback
  have closed (q : Port) (s : IndexedSimulator.State P) (hs : s.stopped=true) :
      ∀ r ∈ (o q s).support, r.2.stopped=true := by
    simp [o,oracle,dispatch,hs]
  have closed' (q : Port) (s : IndexedSimulator.State P) (hs : s.stopped=true) :
      ∀ r ∈ (f q s).support, r.2.stopped=true := by
    intro r hr
    obtain ⟨t,ht,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    change r∈(if t.2.stopped then (fallback q t.2).map (Prod.map id (mark P)) else PMF.pure t).support at hr
    simp only [closed q s hs t ht,ite_true] at hr
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    rfl
  change ProbOracleComp.runWith f prog s z=ProbOracleComp.runWith o prog s z
  induction prog using ProbOracleComp.induction generalizing s with
  | pure => rfl
  | sample_bind n k ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_apply]
    exact tsum_congr fun i => congrArg _ (ih i s)
  | query_bind q k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    change (((o q s).bind _).bind _ ) z=_
    rw [PMF.bind_bind,PMF.bind_apply,PMF.bind_apply]
    apply tsum_congr;intro r
    apply congrArg
    by_cases bad : r.2.stopped=true
    · simp only [if_pos bad,PMF.bind_map,PMF.bind_apply,Function.comp_apply]
      rw [inactive o closed (k r.1) r.2 bad z live]
      apply ENNReal.tsum_eq_zero.mpr
      intro t
      change _ * (ProbOracleComp.runWith f (k t.1) (mark P t.2)) z=0
      rw [inactive f closed' (k t.1) (mark P t.2) rfl z live,mul_zero]
    · simp only [if_neg bad,PMF.pure_bind]
      exact ih _ _

theorem experiment (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (idx : ℕ) (b : Bool) (fallback : Handler P) (A : Machine 3)
    (z : Word × IndexedSimulator.State P) (live : z.2.stopped=false) :
    A.runWith (continueWith P (oracle P p C d idx b) fallback)
      (encodeTuple [IBE.paramsWord p,d.masterTwist]) {} z =
    IndexedSimulator.experiment P p C d idx b A z :=
  paths P p C d idx b fallback _ _ z live

end Foundations.BonehFranklin.StoppedPaths
