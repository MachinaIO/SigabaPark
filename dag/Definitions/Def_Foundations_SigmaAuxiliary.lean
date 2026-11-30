import Definitions.Def_Foundations_SigmaCircuit

/-! # Auxiliary commitments for computational-HVZK Sigma protocols

Boneh–Shoup v0.6, §§20.4.1–20.4.3. The prover includes auxiliary public
values in the first message and proves the corresponding linear statement.
The simulator samples dummy public values and simulates that statement.
For every test, the distinguishing gap equals the gap of a concrete test on
the auxiliary values. This formulation permits arbitrary public auxiliary laws.
-/
namespace Foundations.SigmaAuxiliary
open Cslib SigmaCompose
variable {C X Y A V T Z : Type}
variable (P : Protocol C V (Y × A) T Z) (R : X → Y → Prop)
variable (prep : X → Y → PMF (A × V)) (dummy : Y → PMF A) (project : V → X)

noncomputable def outer : Protocol C X Y (A × T) Z where
  rel := R
  prover x y := (prep x y).bind fun a =>
    (P.prover a.2 (y,a.1)).map fun ts => ((a.1,ts.1),ts.2)
  accept y t := P.accept (y,t.1) t.2
  extract y t c z d w := project (P.extract (y,t.1) t.2 c z d w)
  sim y c := (dummy y).bind fun a => (P.sim (y,a) c).map fun tz => ((a,tz.1),tz.2)

theorem view (hv : P.HVZK) (valid : ∀ x y,R x y → ∀ a∈(prep x y).support,P.rel a.2 (y,a.1))
    (x y) (hxy : R x y) (c : C) :
    (outer P R prep dummy project).view x y c =
      ((prep x y).map Prod.fst).bind fun a => (P.sim (y,a) c).map fun tz => ((a,tz.1),tz.2) := by
  simp only [Protocol.view,outer,PMF.map_bind,PMF.map_comp,PMF.bind_map,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  rw [hv.2 a.2 (y,a.1) (valid x y hxy a ha) c]
  simp only [Protocol.view,PMF.map_comp,Function.comp_def]

theorem sound (hs : P.Sound) (valid : ∀ y a w,P.rel w (y,a) → R (project w) y) :
    (outer P R prep dummy project).Sound := by
  intro y t c z d w hn ha hb
  exact valid y t.1 _ (hs _ _ _ _ _ _ hn ha hb)

theorem accepts (hv : P.HVZK) (y : Y) (c : C) : ∀ v∈((outer P R prep dummy project).sim y c).support,
    (outer P R prep dummy project).accept y v.1 c v.2 := by
  intro v h
  change v ∈ ((dummy y).bind _).support at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨tz,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact hv.1 (y,a) c tz ht

theorem correct (hv : P.HVZK) (valid : ∀ x y,R x y → ∀ a∈(prep x y).support,P.rel a.2 (y,a.1)) :
    (outer P R prep dummy project).Correct := by
  intro x y hxy c v h
  rw [view P R prep dummy project hv valid x y hxy c,PMF.mem_support_bind_iff] at h
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨tz,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact hv.1 (y,a) c tz ht

noncomputable def auxTest (y : Y) (c : C) (D : ((A × T) × Z) → PMF Bool) (a : A) :=
  (P.sim (y,a) c).bind fun tz => D ((a,tz.1),tz.2)

theorem distinguishing_law (hv : P.HVZK) (valid : ∀ x y,R x y → ∀ a∈(prep x y).support,P.rel a.2 (y,a.1))
    (x y) (hxy : R x y) (c : C) (D : ((A × T) × Z) → PMF Bool) :
    let O := outer P R prep dummy project
    (O.view x y c).bind D = ((prep x y).map Prod.fst).bind (auxTest P y c D) ∧
    (O.sim y c).bind D = (dummy y).bind (auxTest P y c D) := by
  dsimp only
  rw [view P R prep dummy project hv valid x y hxy c]
  constructor <;> simp only [outer,PMF.bind_bind,PMF.bind_map,Function.comp_def,auxTest] <;> rfl

end Foundations.SigmaAuxiliary
