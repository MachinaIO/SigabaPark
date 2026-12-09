import Definitions.Def_Foundations_BonehBoyenNativeDenominators
import Definitions.Def_Foundations_BonehBoyenCollisionAnswer

/-! # Future-slot collisions in an adaptive BB forgery
The unused denominators are independent conditional on the forged word and
all consumed signatures. The exact avoidance probability is raised only
to the number of unused slots. A collision with a consumed valid signature
instead reveals a coefficient whenever the signed triple is fresh.
-/
namespace Foundations.BonehBoyen.UnusedSlots
open SigabaNeo Cslib AdaptiveForgery OnlineSchedule
open scoped ENNReal

theorem avoid {F : Type} (μ : PMF F) (n : ℕ) (u : F) :
    (draws μ n).toOuterMeasure {xs | u∉xs}=(μ.toOuterMeasure {x | x≠u})^n := by
  classical
  induction n with
  | zero => simp [draws,PMF.toOuterMeasure_pure_apply]
  | succ n ih =>
    rw [draws,PMF.toOuterMeasure_bind_apply]
    have e (x : F) : ((draws μ n).map (x::·)).toOuterMeasure {xs | u∉xs} =
        if x=u then 0 else (draws μ n).toOuterMeasure {xs | u∉xs} := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases h : x=u
      · subst x;simp
      · rw [if_neg h]
        apply congrArg
        ext xs;simp [Ne.symm h]
    simp_rw [e]
    rw [pow_succ,←ih,PMF.toOuterMeasure_apply μ {x | x≠u}]
    rw [mul_comm,←ENNReal.tsum_mul_right]
    apply tsum_congr;intro x
    by_cases eq : x=u <;> simp [eq,Set.indicator]

theorem adaptive {F : Type} (μ : PMF F) (p : Signature.Params) (Q : ℕ)
    (ans : Word → F → Word) (guess : Word × Journal → F) (A : Machine 1) (input : Word)
    (z : Word × Journal) :
    ((draws μ Q).bind (fun xs => A.runWith (queue p ans) input ([],xs))).toOuterMeasure
        {t | (t.1,t.2.1)=z ∧ guess z∉t.2.2} =
      (A.runWith (oracle p Q (fun w => μ.map (ans w))) input []) z *
        (μ.toOuterMeasure {x | x≠guess z})^(Q-z.2.length) := by
  classical
  rw [←NativeDenominators.adaptive,PMF.toOuterMeasure_bind_apply]
  have e (t : Word × Journal) : ((reserve μ Q t.2).map (t.1,·)).toOuterMeasure
      {r | (r.1,r.2.1)=z ∧ guess z∉r.2.2} =
      if t=z then (μ.toOuterMeasure {x | x≠guess z})^(Q-z.2.length) else 0 := by
    simp only [reserve,PMF.map_comp,PMF.toOuterMeasure_map_apply]
    by_cases same : t=z
    · subst t
      simpa [Set.preimage,Function.comp_def] using avoid μ (Q-z.2.length) (guess z)
    · simp [Set.preimage,Function.comp_def,same]
  simp_rw [e]
  simp [mul_ite]

theorem distinct_pair {F : Type} [Field F] (a b h m r w n t v : F)
    (nh : h≠0) (first : w*(a+m+b*r)=h) (second : v*(a+n+b*t)=h)
    (fresh : (m,r,w)≠(n,t,v)) : (m,r)≠(n,t) := by
  rintro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have nz : a+m+b*r≠0 := by intro z;exact nh (by simpa [z] using first.symm)
  exact fresh (by rw [mul_right_cancel₀ nz (first.trans second.symm)])

theorem signed_collision (P : PuncturedPoints.CP) (hq : 3<P.val.q) (a b h m r w n t v : PuncturedPoints.F P)
    (nh : h≠0) (first : w*(a+m+b*r)=h) (second : v*(a+n+b*t)=h)
    (fresh : (m,r,w)≠(n,t,v)) (hit : m+b*r=n+b*t) :
    ((CollisionAnswer.stage P false).M.run (encodeTuple (CurveField.fields P.val.q [m.val,r.val,n.val,t.val]))).support
      ⊆ SearchWrapper.sdhOK P.val b.val :=
  (CollisionAnswer.accepted P hq false b m r n t (distinct_pair a b h m r w n t v nh first second fresh) hit).2
end Foundations.BonehBoyen.UnusedSlots
