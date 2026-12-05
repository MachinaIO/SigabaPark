import Definitions.Def_Foundations_RandomPrefixAgreement

/-! # Randomized prefix encoding for arbitrary keyed maps (Theorem 6.9)
The relation is reflexive, so a collision of distinct source queries is a
conflict. The reductions send only compatible queries to the base oracle. -/
namespace Foundations.RandomPrefixFull
open SigabaNeo Cslib EncodedPRF RandomPrefixGuard RandomPrefixHybrid

theorem security {K M X Y : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (e : K → M → X) (r : X → X → Prop) (refl : ∀ x,r x x) (sym : Symmetric r)
    (ε : ℝ) (hn : 0 ≤ ε) (pair : ∀ x y, x ≠ y → prob μ (fun k => r (e k x) (e k y)) ≤ ε)
    (Q : ℕ) (a : Tree M Y) (depth : ∀ f, (transcript f a).2.length ≤ Q) (F : PMF (X → Y)) :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    let V := Probability.PMF.uniformOfFintype (M → Y)
    let w := fun b G => guarded r (fun k => e k) μ G a b
    |prob (source (fun k => e k) μ F) (fun z => (transcript z.2 a).1=true) -
      prob V (fun f => (transcript f a).1=true)| ≤
      max |w false F - w false U| |w true F - w true U| + (Q.choose 2 : ℝ)*ε := by
  classical
  let U := Probability.PMF.uniformOfFintype (X → Y)
  let V := Probability.PMF.uniformOfFintype (M → Y)
  let real := source (fun k => e k) μ F
  let ideal := joint μ V
  let won := fun z : K × (M → Y) => (transcript z.2 a).1=true
  let bad := fun z : K × (M → Y) => conflict r (e z.1) [] z.2 a
  let stop := fun b (z : K × (M → Y)) => if bad z then b=true else won z
  let w := fun b G => guarded r (fun k => e k) μ G a b
  have obs (b : Bool) (G : PMF (X → Y)) : w b G = prob (source (fun k => e k) μ G) (stop b) := by
    unfold w RandomPrefixHybrid.guarded source prob
    rw [PMF.toOuterMeasure_map_apply]
    congr 2
    ext z
    have hp := (path r sym (e z.1) b z.2 a [] (by simp [Bad])).1
    change (transcript z.2 (guardQuery r (e z.1) b [] a)).1 = true ↔ _
    rw [hp]
    change _ ↔ stop b (z.1,z.2 ∘ e z.1)
    by_cases h : conflict r (e z.1) [] (z.2 ∘ e z.1) a <;> simp [stop,bad,won,h]
  have independent : ideal = V.bind fun f => μ.map fun k => (k,f) := by
    unfold ideal joint
    simp only [←PMF.bind_pure_comp]
    exact PMF.bind_comm ..
  have normalized (b : Bool) : w b U = prob ideal (stop b) := by
    have h := RandomPrefixAgreement.agree μ e r refl sym a b
    convert h using 3
    rename_i z; by_cases hc : bad z <;> simp_all [stop,bad,won]
  have ideal_win : prob ideal won = prob V (fun f => (transcript f a).1=true) := by
    have eq : ideal.map Prod.snd = V := by
      rw [independent,PMF.map_bind]
      simp [PMF.map_comp,Function.comp_def,←PMF.bind_pure_comp]
    unfold prob
    conv_rhs => rw [←eq,PMF.toOuterMeasure_map_apply]
    rfl
  have risk : prob ideal bad ≤ (Q.choose 2 : ℝ)*ε := by
    let D := V.map fun f => (transcript f a).2
    have h := RandomPrefixRisk.mixed μ (fun k => e k) r sym ε hn pair Q D (by
      rintro xs hx; change xs ∈ (V.map (fun f => (transcript f a).2)).support at hx; rw [PMF.support_map] at hx; obtain ⟨f,_,rfl⟩ := hx; exact depth f)
    have eq : ideal.map (fun z => decide (bad z)) = D.bind (fun xs => μ.map fun k =>
        decide (Bad (fun x y => r (e k x) (e k y)) xs)) := by
      rw [independent,PMF.map_bind]
      simp [D,PMF.bind_map,PMF.map_comp,Function.comp_def,bad,conflict]; rfl
    unfold prob at *
    rw [←eq,PMF.toOuterMeasure_map_apply] at h
    simpa only [Set.preimage,Set.mem_ofPred_eq,decide_eq_true_eq] using h
  have lo (D : PMF (K × (M → Y))) : prob D (stop false) ≤ prob D won := by
    apply Signature.prob_mono
    intro z h; by_cases hz : bad z <;> simp_all [stop]
  have hi (D : PMF (K × (M → Y))) : prob D won ≤ prob D (stop true) := by
    apply Signature.prob_mono
    intro z h; by_cases hz : bad z <;> simp [stop,hz,h]
  have below := union_le ideal won (stop false) bad (by intro z h; by_cases hz : bad z <;> simp [stop,hz,h])
  have above := union_le ideal (stop true) won bad (by intro z h; by_cases hz : bad z <;> simp_all [stop])
  change |prob real won - _| ≤ max |w false F - w false U| |w true F - w true U| + _
  rw [←ideal_win,normalized,normalized,obs,obs]
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [hi real,le_abs_self (prob real (stop true) - prob ideal (stop true)),
      le_max_right |prob real (stop false)-prob ideal (stop false)| |prob real (stop true)-prob ideal (stop true)|]
  · linarith [lo real,neg_abs_le (prob real (stop false) - prob ideal (stop false)),
      le_max_left |prob real (stop false)-prob ideal (stop false)| |prob real (stop true)-prob ideal (stop true)|]

end Foundations.RandomPrefixFull
