import Definitions.Def_Foundations_PKE_HybridRelayLaw

/-! Boneh–Shoup Theorem 11.1 (pp. 439–440). A hybrid counts valid left/right
requests. At the pivot the relay delegates to its single SS challenge, and
uses the public encryption law locally before and after it. The endpoints use
the actual adversary clock, including when it makes zero admissible requests. -/
namespace Foundations.PKE.PublicHybrid
open SigabaNeo Cslib
abbrev W := List Bool
variable (p : Params) (I : Impl sig)
noncomputable def counted (b : Bool) (pk : W) (q : Fin 1 × W) (n : ℕ) :=
  match encAnswer p I b pk q.2 with
  | none => PMF.pure ([],n)
  | some μ => μ.map fun c => (c,n+1)
noncomputable def hybrid (j : ℕ) (pk : W) (q : Fin 1 × W) (n : ℕ) :=
  counted p I (decide (n<j)) pk q n
noncomputable def exp (j : ℕ) (A : Machine 1) :=
  (keyGen p I).bind fun k => A.runWith (hybrid p I j k.1) (view p k.1) 0
def rel (j n : ℕ) := (n,decide (j<n))
noncomputable def relay {σ : Type} (pk : W) (j : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (s : ℕ × σ) :=
  if s.1=j then
    if HybridRelay.valid p q.2 then (O q s.2).map fun r => (r.1,s.1+1,r.2)
    else PMF.pure ([],s)
  else (counted p I (decide (s.1<j)) pk q s.1).map fun r => (r.1,r.2,s.2)

theorem pivot (pk : W) (j : ℕ) (b : Bool) (q : Fin 1 × W) (n : ℕ) :
    relay p I pk j (ssOracle p I b pk) q (rel j n) =
    (hybrid p I (j+if b then 1 else 0) pk q n).map fun r => (r.1,rel j r.2) := by
  by_cases h : n=j
  · subst n
    have he : decide (j < j + (if b then 1 else 0)) = b := by cases b <;> simp
    simp only [relay,rel,lt_self_iff_false,decide_false,ite_true,HybridRelay.valid_eq p I b pk,
      ssOracle,Bool.false_eq_true,ite_false,hybrid,he,counted]
    cases encAnswer p I b pk q.2 <;> simp [PMF.map_comp,Function.comp_def]
  · have he : decide (n < j + (if b then 1 else 0)) = decide (n<j) := by
      cases b <;> simp <;> omega
    have hi : decide (j<n+1) = decide (j<n) := by
      by_cases z : j<n <;> simp [z,show (j<n+1) ↔ (j<n) by omega]
    change (if n=j then _ else (counted p I (decide (n<j)) pk q n).map _) = _
    rw [if_neg h]
    unfold hybrid
    rw [he]
    unfold counted
    cases encAnswer p I (decide (n<j)) pk q.2 <;> simp only [PMF.pure_map,PMF.map_comp,Function.comp_def,rel,hi]

theorem simulate (pk : W) (A : Machine 1) (j : ℕ) (b : Bool) :
    A.runWith (relay p I pk j (ssOracle p I b pk)) (view p pk) (rel j 0) =
    (A.runWith (hybrid p I (j+if b then 1 else 0) pk) (view p pk) 0).map
      fun r => (r.1,rel j r.2) :=
  OneShot.runWith_relabel _ _ _ (pivot p I pk j b) _ 0

theorem erase (pk : W) (A : Machine 1) (b : Bool) :
    A.runWith (cpaOracle p I b pk) (view p pk) () =
    (A.runWith (counted p I b pk) (view p pk) 0).map fun r => (r.1,()) := by
  apply OneShot.runWith_relabel _ _ (fun _ : ℕ => ()) _ _ 0
  intro q n
  simp only [cpaOracle,counted]
  cases encAnswer p I b pk q.2 <;> simp [PMF.map_comp,Function.comp_def]

theorem top (pk : W) (A : Machine 1) :
    A.runWith (hybrid p I A.time pk) (view p pk) 0 =
    A.runWith (counted p I true pk) (view p pk) 0 := by
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (view p pk)).1
  apply runWith_congr_budget _ _ id A.time _ _ (hb.of_le (fun q => by rcases q with _ | _ <;> simp)) 0 (by simp)
  · intro q s hs; simp [hybrid,show s<A.time from hs]
  · intro q s r hr
    unfold hybrid counted at hr
    split at hr
    · simpa using (PMF.mem_support_pure_iff ..).mp hr ▸ Nat.le_succ s
    · obtain ⟨c,h,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact le_rfl

theorem endpoints (A : Machine 1) (b : Bool) :
    outputsOne (oneChannelExp p I (cpaOracle p I) () b A) =
    outputsOne (exp p I (if b then A.time else 0) A) := by
  have eq : oneChannelExp p I (cpaOracle p I) () b A =
      (exp p I (if b then A.time else 0) A).map (fun r => (r.1,())) := by
    unfold oneChannelExp exp
    rw [PMF.map_bind]
    congr 1
    funext k
    rw [erase]
    cases b
    · have he : hybrid p I 0 k.1 = counted p I false k.1 := by funext q s; simp [hybrid]
      simp [he]
    · simp [top]
  rw [eq,outputsOne,prob,PMF.toOuterMeasure_map_apply]
  rfl

theorem telescope (A : Machine 1) :
    |outputsOne (oneChannelExp p I (cpaOracle p I) () false A) -
      outputsOne (oneChannelExp p I (cpaOracle p I) () true A)| ≤
    ∑ j ∈ Finset.range A.time, |outputsOne (exp p I j A)-outputsOne (exp p I (j+1) A)| := by
  rw [endpoints,endpoints]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  exact (Finset.sum_range_sub' (fun j => outputsOne (exp p I j A)) _ ▸
    Finset.abs_sum_le_sum_abs (fun j => outputsOne (exp p I j A)-outputsOne (exp p I (j+1) A)) _)

end Foundations.PKE.PublicHybrid
