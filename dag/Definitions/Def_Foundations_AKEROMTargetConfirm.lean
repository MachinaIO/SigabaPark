import Definitions.Def_Foundations_AKEROMTargetHost

/-! # Guessing AKE confirmation before querying its programmed ROM point
A public query to the target returns the entire programmed ROM value.
Other public queries use the genuine memoized ROM, including repeats and
overlong queries. Successful comparisons in runs without a target query
have probability bounded by the machine clock divided by the tag space.
-/
namespace Foundations.AKEROMTargetConfirm
open SigabaNeo Cslib AKEPartner AKEConfirmation AKEROMTargetHost

def action (p : ROM.Params) (x : W) (q : Q 2) (_ : History) : Action :=
  if q.1=0 then .check q.2 else if q.2=x ∧ q.2.length≤p.maxInput then .expose else .normal

noncomputable def host (p : ROM.Params) (x v : W) (q : Q 2) (s : History) :=
  if q.1=0 then PMF.pure ([],s) else AKEROMTargetHost.step p x v true q.2 s

theorem independent (p : ROM.Params) (x v : W) (q : Q 2) (s : History)
    (notExposed : action p x q s≠.expose) : host p x v q s=host p x [] q s := by
  by_cases tag : q.1=0
  · simp [host,tag]
  by_cases wide : q.2.length>p.maxInput
  · simp [host,tag,AKEROMTargetHost.step,wide]
  have ne : q.2≠x := by intro h;subst x;exact notExposed (by simp [action,tag,not_lt.mp wide])
  simp [host,tag,AKEROMTargetHost.step,ne]

private theorem flags (p : ROM.Params) (x v k : W) :
    OracleComp.IdenticalUntilBad
      (AKEConfirmation.oracle (host p x v) (action p x) (some k))
      (AKEConfirmation.oracle (host p x []) (action p x) (some k))
      (fun t => t.exposed=true) := by
  constructor
  · intro q t clean w t' endclean
    by_cases eq : action p x q t.base=.expose
    · have a : t.exposed=false := Bool.eq_false_iff.mpr clean
      have b : t'.exposed=false := Bool.eq_false_iff.mpr endclean
      have zero (u : W) : AKEConfirmation.oracle (host p x u) (action p x) (some k) q t (w,t')=0 := by
        apply (PMF.apply_eq_zero_iff ..).mpr
        intro mem
        obtain ⟨r,_,pair⟩ := (PMF.mem_support_map_iff ..).mp mem
        have h := congrArg (fun z : W × State History => z.2.exposed) pair
        simp [next,a,b,eq] at h
      rw [zero,zero]
    · simp only [AKEConfirmation.oracle,independent p x v q t.base eq]
  all_goals
    intro q t started o h
    obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    simp [next,started]

noncomputable def score (p : ROM.Params) (x v k : W) (A : Machine 2) (input : W) (s : History) :=
  (A.runWith (AKEConfirmation.oracle (host p x v) (action p x) (some k)) input {base:=s}).toOuterMeasure
    {r | k∈r.2.guesses ∧ r.2.exposed=false}

theorem no_query (p : ROM.Params) (x : W) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ) :
    (∑' k, (uniformWord n) k * score p x (make k) k A input s) ≤ (A.time : ENNReal)*((1:ENNReal)/2^n) := by
  classical
  have one (k : W) : score p x (make k) k A input s≤
      AKEConfirmation.score (host p x []) (action p x) A input k s true := by
    unfold score AKEConfirmation.score
    rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply tsum_le_tsum
    rintro ⟨w,t⟩
    by_cases clean : t.exposed=false
    · have h := (flags p x (make k) k).probOracleComp.run_apply (A.machine.runOracle A.time input)
          ({base:=s} : State History) w t (by simp [clean])
      change A.runWith _ input _ (w,t)=A.runWith _ input _ (w,t) at h
      simp [Set.indicator,Set.preimage,clean,h]
    · simp [Set.indicator,Set.preimage,clean]
  have h := blind_bound (host p x []) (action p x) A input s n
  rw [PMF.bind_apply] at h
  exact (tsum_le_tsum (fun k => mul_le_mul_right (one k) _)).trans h

end Foundations.AKEROMTargetConfirm
