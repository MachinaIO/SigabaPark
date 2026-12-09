import Definitions.Def_Foundations_SigmaVectorContinuation

/-! # Invalid-triple masking on a clocked tape (Lemmas 12.5 and 12.7)

The arithmetic stage consumes the group elements and sampled exponents.
Discrete logarithms occur only in the proof that the ideal images are uniform.
Costs are those of the vector sampler and the supplied group evaluator. -/
namespace Foundations.CramerShoupMaskMachines
open Cslib SigabaNeo Probability.PMF LinearSigma.Generic Turing.MultiTapeTM
variable {q : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod q) G]
abbrev Z (q : ℕ) := ZMod q
def pair (g u v w : G) (x : Fin 2 → Z q) : Fin 2 → G :=
  ![x 0 • g+x 1 • u,x 0 • v+x 1 • w]
def quad (g u v w v' w' : G) (ρ ρ' : Z q) (x : Fin 4 → Z q) : Fin 4 → G :=
  ![x 0 • g+x 1 • u,x 2 • g+x 3 • u,(x 0+ρ*x 2) • v+(x 1+ρ*x 3) • w,
    (x 0+ρ'*x 2) • v'+(x 1+ρ'*x 3) • w']

private theorem image {k : ℕ} (g : G) (hg : Function.Bijective (fun a : Z q => a • g))
    (f : (Fin k → Z q) → (Fin k → G)) (inj : Function.Injective f) :
    (uniformOfFintype _).map f = uniformOfFintype _ := by
  let s := Equiv.piCongrRight (fun _ : Fin k => Equiv.ofBijective _ hg)
  have sur := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj,Fintype.card_congr s⟩
  exact uniformOfFintype_map_equiv (Equiv.ofBijective f sur)

theorem pair_uniform (g : G) (hg : Function.Bijective (fun a : Z q => a • g)) (a b c : Z q)
    (invalid : c ≠ a*b) :
    (uniformOfFintype _).map (pair (q:=q) g (a • g) (b • g) (c • g)) = uniformOfFintype _ := by
  apply image g hg
  intro x y e
  have h (i : Fin 2) := congrFun e i
  have h₁ : x 0+x 1*a=y 0+y 1*a := hg.1 (by simpa [pair,add_smul,smul_smul] using h 0)
  have h₂ : x 0*b+x 1*c=y 0*b+y 1*c := hg.1 (by simpa [pair,add_smul,smul_smul] using h 1)
  have h₃ : (c-a*b)*(x 1-y 1)=0 := by linear_combination h₂-b*h₁
  have d := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr invalid))
  have d' : x 0=y 0 := by rw [d] at h₁; exact add_right_cancel h₁
  funext i; fin_cases i <;> assumption

theorem quad_uniform (g : G) (hg : Function.Bijective (fun a : Z q => a • g))
    (a b c b' c' ρ ρ' : Z q) (i₁ : c ≠ a*b) (i₂ : c' ≠ a*b') (diff : ρ ≠ ρ') :
    (uniformOfFintype _).map (quad g (a • g) (b • g) (c • g) (b' • g) (c' • g) ρ ρ') =
      uniformOfFintype _ := by
  apply image g hg
  intro x y e
  have h (i : Fin 4) := congrFun e i
  have p : x 0+x 1*a=y 0+y 1*a := hg.1 (by simpa [quad,add_smul,smul_smul] using h 0)
  have s : x 2+x 3*a=y 2+y 3*a := hg.1 (by simpa [quad,add_smul,smul_smul] using h 1)
  have l : (x 0+ρ*x 2)*b+(x 1+ρ*x 3)*c=(y 0+ρ*y 2)*b+(y 1+ρ*y 3)*c :=
    hg.1 (by simpa [quad,add_smul,smul_smul] using h 2)
  have r : (x 0+ρ'*x 2)*b'+(x 1+ρ'*x 3)*c'=(y 0+ρ'*y 2)*b'+(y 1+ρ'*y 3)*c' :=
    hg.1 (by simpa [quad,add_smul,smul_smul] using h 3)
  have l' : (c-a*b)*((x 1-y 1)+ρ*(x 3-y 3))=0 := by linear_combination l-b*p-b*ρ*s
  have r' : (c'-a*b')*((x 1-y 1)+ρ'*(x 3-y 3))=0 := by linear_combination r-b'*p-b'*ρ'*s
  have u := (mul_eq_zero.mp l').resolve_left (sub_ne_zero.mpr i₁)
  have v := (mul_eq_zero.mp r').resolve_left (sub_ne_zero.mpr i₂)
  have w : (ρ-ρ')*(x 3-y 3)=0 := by linear_combination u-v
  have d := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr diff))
  have d₁ : x 1=y 1 := by linear_combination u-ρ*d
  have d₀ : x 0=y 0 := by linear_combination p-a*d₁
  have d₂ : x 2=y 2 := by linear_combination s-a*d
  funext i; fin_cases i <;> assumption

theorem sampled {k : ℕ} (f : (Fin k → Z q) → (Fin k → G))
    (uniform : (uniformOfFintype _).map f = uniformOfFintype _) (t cap : ℕ) (E : Machine)
    (input : Word) (fits : (frame []++input).length ≤ cap) (read : Word → Fin k → G)
    (arithmetic : ∀ w : Word,w.length=t*k → (E.run (frame w++input)).map read =
      PMF.pure (f (LinearSigma.unpack q t k w))) :
    dist (((SigmaVectorContinuation.machine k t cap E).run (frame []++input)).map read)
      (uniformOfFintype (Fin k → G)) ≤ k*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  have h := SigmaVectorContinuation.approximation t k cap E input fits read (fun x => PMF.pure (f x)) arithmetic
  change dist _ ((uniformOfFintype _).map f) ≤ _ at h
  rwa [uniform] at h
end Foundations.CramerShoupMaskMachines
