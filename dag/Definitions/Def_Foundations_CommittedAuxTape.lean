import Definitions.Def_Foundations_CommittedPadMachines
import Definitions.Def_Foundations_EncryptedCircuitLanguages

/-! # Auxiliary ciphertexts for the native range and committed-circuit proofs

A real setup has one shared nonce and m random bases. The simulator samples
that nonce and two independent vectors of m dummy group elements. -/
namespace Foundations.CommittedAuxTape
open SigabaNeo Cslib Probability.PMF CommittedCircuitVector SigmaCircuit LinearSigma.Generic Turing.MultiTapeTM
variable {q n m : ℕ} [Fact q.Prime] {G V : Type} [Fintype G] [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup V] [Module (ZMod q) V]
abbrev Z (q : ℕ) := ZMod q

def single (s : Fin (1+m) → Z q) := (s 0,fun i : Fin m => s (Fin.natAdd 1 i))
def real (g : G) (F : Gates q n m V) (x : Assignment q n) (s : Fin (1+m) → Z q) :=
  let z := single s
  (aux g F x z.1 (fun i => z.2 i • g),Fin.cons (α:=fun _ => Z q) z.1 x)
def dummy (g : G) (s : Fin (1+(m+m)) → Z q) : Aux G m :=
  let z := single s
  (z.1 • g,fun i => z.2 (Fin.castAdd m i) • g,fun i => z.2 (Fin.natAdd m i) • g)

private def split (k : ℕ) : (Fin (1+k) → Z q) ≃ Z q × (Fin k → Z q) :=
  (Fin.appendEquiv 1 k).symm.trans ((Equiv.funUnique (Fin 1) (Z q)).prodCongr (Equiv.refl _))

theorem real_uniform (g : G) (hg : Function.Bijective (fun a : Z q => a • g))
    (F : Gates q n m V) (x : Assignment q n) :
    (uniformOfFintype _).map (real g F x) = prepare g x F := by
  let s := Equiv.ofBijective _ hg
  let e := (split (q:=q) m).trans ((Equiv.refl _).prodCongr (Equiv.piCongrRight (fun _ => s)))
  let f := fun z : Z q × (Fin m → G) => (aux g F x z.1 z.2,Fin.cons (α:=fun _ => Z q) z.1 x)
  change (uniformOfFintype _).map (f ∘ e) = _
  rw [←PMF.map_comp,uniformOfFintype_map_equiv,←uniformOfFintype_prod]
  simp [prepare,PMF.map_bind,PMF.map_comp,Function.comp_def,f]

theorem dummy_uniform (g : G) (hg : Function.Bijective (fun a : Z q => a • g))
    (F : Gates q n m V) :
    (uniformOfFintype _).map (dummy (q:=q) (m:=m) g) = dummyAux g F := by
  let s := Equiv.ofBijective _ hg
  let h := Equiv.piCongrRight (fun _ : Fin m => s)
  let e := (split (q:=q) (m+m)).trans ((Equiv.refl _).prodCongr
    ((Fin.appendEquiv m m).symm.trans (h.prodCongr h)))
  let f := fun z : Z q × ((Fin m → G) × (Fin m → G)) => (z.1 • g,z.2)
  change (uniformOfFintype _).map (f ∘ e) = _
  rw [←PMF.map_comp,uniformOfFintype_map_equiv,←uniformOfFintype_prod]
  simp [dummyAux,PMF.map_bind,PMF.map_comp,Function.comp_def,f]

theorem realization {B : Type} [Fintype B] {k : ℕ} (f : (Fin k → Z q) → B) (ideal : PMF B)
    (hi : (uniformOfFintype _).map f = ideal) (t cap : ℕ) (E : Machine) (input : Word)
    (fits : (frame []++input).length ≤ cap) (read : Word → B)
    (arith : ∀ w : Word,w.length=t*k → (E.run (frame w++input)).map read =
      PMF.pure (f (LinearSigma.unpack q t k w))) :
    dist (((SigmaVectorContinuation.machine k t cap E).run (frame []++input)).map read) ideal ≤
      k*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  have h := SigmaVectorContinuation.approximation t k cap E input fits read (fun r => PMF.pure (f r)) arith
  change dist _ ((uniformOfFintype _).map f) ≤ _ at h
  rwa [hi] at h
end Foundations.CommittedAuxTape
