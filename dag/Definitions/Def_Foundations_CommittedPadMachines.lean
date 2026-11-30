import Definitions.Def_Foundations_SigmaVectorContinuation
import Definitions.Def_Foundations_CommittedCircuit

/-! # Native real and dummy pad-pair samplers for the one-DDH reduction

A supplied group evaluator performs two scalar multiplications from packed
coins and retains the input base. The same compiled randomness prefix serves
the one-exponent real case and the two-exponent random case. -/
namespace Foundations.CommittedPadMachines
open SigabaNeo Cslib LinearSigma LinearSigma.Generic Probability.PMF Turing.MultiTapeTM
variable {q : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod q) G]
def real (g v : G) (r : Fin 1 → ZMod q) := (r 0 • g,r 0 • v)
def dummy (g : G) (r : Fin 2 → ZMod q) := (r 0 • g,r 1 • g)

theorem real_uniform (g v : G) : (uniformOfFintype (Fin 1 → ZMod q)).map (real g v) =
    CommittedCircuit.realPair (q:=q) g v := by
  let e := Equiv.funUnique (Fin 1) (ZMod q)
  rw [CommittedCircuit.realPair,← uniformOfFintype_map_equiv e,PMF.map_comp]
  rfl

theorem dummy_uniform (g : G) (hg : Function.Bijective (fun r : ZMod q => r • g)) :
    (uniformOfFintype (Fin 2 → ZMod q)).map (dummy g) = CommittedCircuit.randomPair := by
  let s := Equiv.ofBijective (fun r : ZMod q => r • g) hg
  exact uniformOfFintype_map_equiv ((finTwoArrowEquiv (ZMod q)).trans (s.prodCongr s))

theorem real_run (g v : G) (t cap : ℕ) (E : Machine) (rest : Word)
    (fits : (frame []++rest).length ≤ cap) (read : Word → G × G)
    (arith : ∀ w : Word, w.length=t*1 → (E.run (frame w++rest)).map read =
      PMF.pure (real g v (unpack q t 1 w))) :
    dist (((SigmaVectorContinuation.machine 1 t cap E).run (frame []++rest)).map read)
      (CommittedCircuit.realPair (q:=q) g v) ≤ ((2^t%q : ℕ):ℝ)/(2:ℝ)^t := by
  have h := SigmaVectorContinuation.approximation t 1 cap E rest fits read
    (fun r => PMF.pure (real g v r)) arith
  change dist _ ((uniformOfFintype _).map (real g v)) ≤ _ at h
  simpa only [real_uniform,Nat.cast_one,one_mul] using h

theorem dummy_run (g : G) (hg : Function.Bijective (fun r : ZMod q => r • g))
    (t cap : ℕ) (E : Machine) (rest : Word)
    (fits : (frame []++rest).length ≤ cap) (read : Word → G × G)
    (arith : ∀ w : Word, w.length=t*2 → (E.run (frame w++rest)).map read =
      PMF.pure (dummy g (unpack q t 2 w))) :
    dist (((SigmaVectorContinuation.machine 2 t cap E).run (frame []++rest)).map read)
      CommittedCircuit.randomPair ≤ 2*(((2^t%q : ℕ):ℝ)/(2:ℝ)^t) := by
  have h := SigmaVectorContinuation.approximation t 2 cap E rest fits read
    (fun r => PMF.pure (dummy g r)) arith
  change dist _ ((uniformOfFintype _).map (dummy g)) ≤ _ at h
  simpa only [dummy_uniform g hg,Nat.cast_ofNat] using h

end Foundations.CommittedPadMachines
