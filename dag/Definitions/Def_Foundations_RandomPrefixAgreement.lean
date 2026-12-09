import Definitions.Def_Foundations_RandomPrefixHybrid

/-! # Ideal guarded runs for noninjective randomized encoders
An unguarded random function pulled back along the encoder agrees with a fresh
source function on each conflict-free transcript. The guard's fallback output
is constant on the complement, so the two guarded output laws agree exactly. -/
namespace Foundations.RandomPrefixAgreement
open Cslib SigabaNeo EncodedPRF HashComposeTrace RandomPrefixGuard RandomPrefixHybrid
abbrev Observation (K M Y : Type) := K × View M Y

theorem stopped_event {Z : Type} (D V : PMF Z) (bad won : Z → Prop)
    (eq : ∀ z, ¬bad z → D z=V z) (b : Bool) :
    prob D (fun z => if @decide (bad z) (Classical.propDecidable _) then b=true else won z) =
    prob V (fun z => if @decide (bad z) (Classical.propDecidable _) then b=true else won z) := by
  classical
  have safe (A : Set Z) (off : ∀ z ∈ A, ¬ bad z) : D.toOuterMeasure A = V.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply tsum_congr; intro z
    by_cases hz : z∈A
    · simp [Set.indicator,hz,eq z (off z hz)]
    · simp [Set.indicator,hz]
  let A : Set Z := {z | if bad z then b=true else won z}
  simp only [decide_eq_true_eq]
  change (D.toOuterMeasure A).toReal = (V.toOuterMeasure A).toReal
  cases b with
  | false => rw [safe _ (by intro z h;simpa [A] using (show ¬bad z from by by_contra hb;simp [A,hb] at h))]
  | true =>
    have hD := Probability.PMF.toOuterMeasure_toReal_add_compl D A
    have hV := Probability.PMF.toOuterMeasure_toReal_add_compl V A
    have hc := safe Aᶜ (by intro z h hb;exact h (by simp [A,hb]))
    rw [hc] at hD
    linarith

theorem agree {K M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (e : K → M → X) (r : X → X → Prop)
    (refl : ∀ x,r x x) (sym : Symmetric r) (a : Tree M Y) (b : Bool) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    guarded r e μ U a b = prob (joint μ V) (fun z =>
      if @decide (conflict r (e z.1) [] z.2 a) (Classical.propDecidable _) then b=true else (transcript z.2 a).1=true) := by
  classical
  let U := Probability.PMF.uniformOfFintype (X → Y)
  let V := Probability.PMF.uniformOfFintype (M → Y)
  let R := μ.bind fun k => (U.map (fun g => record (g ∘ e k) a)).map (k,·)
  let I := μ.bind fun k => (V.map fun f => record f a).map (k,·)
  let bad := fun z : Observation K M Y => Bad (fun u v => r (e z.1 u) (e z.1 v)) (z.2.2.map Prod.fst)
  let won := fun z : Observation K M Y => z.2.1=true
  have equal (z : Observation K M Y) (good : ¬bad z) : R z = I z := by
    unfold R I
    rw [Probability.PMF.bind_map_prodMk_apply,Probability.PMF.bind_map_prodMk_apply,atom]
    intro u hu v hv h
    by_contra ne
    exact good ⟨u,List.mem_toFinset.mp hu,v,List.mem_toFinset.mp hv,ne,by change r (e z.1 u) (e z.1 v); rw [h]; apply refl⟩
  let stop := fun z : Observation K M Y => if bad z then b=true else won z
  have h := stopped_event R I bad won equal b
  simp only [decide_eq_true_eq] at h
  change prob R stop = prob I stop at h
  let tag := fun (z : K × (M → Y)) => (z.1,record z.2 a)
  have hr : R = (joint μ U).map (fun z => tag (z.1,z.2 ∘ e z.1)) := by
    simp only [R,joint,PMF.map_bind,PMF.map_comp,Function.comp_def,tag]
  have hi : I = (joint μ V).map tag := by simp only [I,joint,PMF.map_bind,PMF.map_comp,Function.comp_def,tag]
  have rep (z : K × (M → Y)) : stop (tag z) ↔
      (if conflict r (e z.1) [] z.2 a then b=true else (transcript z.2 a).1=true) := by
    have er := erases z.2 a
    have tr : (record z.2 a).2.map Prod.fst = (transcript z.2 a).2 := congrArg Prod.snd er
    have bb : (record z.2 a).1 = (transcript z.2 a).1 := congrArg Prod.fst er
    by_cases h : Bad (fun u v => r (e z.1 u) (e z.1 v)) (transcript z.2 a).2 <;> simp [stop,tag,bad,won,conflict,tr,bb,h]
  rw [hr,hi] at h
  unfold prob at h
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply] at h
  unfold RandomPrefixHybrid.guarded prob
  convert h using 3
  · ext z
    have ok := (path r sym (e z.1) b z.2 a [] (by simp [Bad])).1
    change (transcript z.2 (guardQuery r (e z.1) b [] a)).1=true ↔ stop (tag (z.1,z.2 ∘ e z.1))
    rw [ok,rep];by_cases hz : conflict r (e z.1) [] (z.2 ∘ e z.1) a <;> simp [hz]
  · ext z
    change _ ↔ stop (tag z)
    rw [rep];simp

end Foundations.RandomPrefixAgreement
