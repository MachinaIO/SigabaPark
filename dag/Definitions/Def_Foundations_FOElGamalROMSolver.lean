import Definitions.Def_Foundations_FOElGamalInversion
import Definitions.Def_Foundations_HybridROMNative
/-! # CDH wrapper for a ROM ElGamal inverter
Blinding, input preparation, the local oracle simulation and subtraction
run on the same closed machine. The input and subtraction machines
describe the group encoding, and the inverter itself is unrestricted. -/
namespace Foundations.FOElGamalROMSolver
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic Turing.MultiTapeTM
open FOElGamalInversion
variable {q : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
structure Format (g : ZMod q ≃ G) (t : ℕ) where
  cap : ℕ
  challenge : G → G → Word
  input : G → G → G → Word
  element : G → Word
  read : Word → G
  prep : Machine
  subtract : Machine
  challengeFits : ∀ u v,(frame []++challenge u v).length≤cap
  fits : ∀ u v y,(frame (input u v y)++element y).length≤cap
  prepare : ∀ u v (bits : Word),bits.length=t →
    let y := g (FOScalarROM.read q bits)
    prep.run (frame bits++challenge u v)=PMF.pure (frame (input u v y)++element y)
  difference : ∀ y raw,(subtract.run (frame raw++element y)).map read=PMF.pure (y-read raw)

variable {g : ZMod q ≃ G} {t : ℕ} (P : Format g t) (h : ROM.Params) (A : Machine 1)
noncomputable def solver (u v y : G) := (A.runWith (fun q => ROM.hash h true q.2)
  (P.input u v y) ROM.empty).map (fun z => P.read z.1)

noncomputable def operations : Ops g (solver P h A) t where
  cap := P.cap
  challenge := P.challenge
  solverInput := P.input
  element := P.element
  read := P.read
  prep := P.prep
  attack := HybridROMNative.machine h A
  subtract := P.subtract
  challengeFits := P.challengeFits
  fits := P.fits
  prepare := P.prepare
  attackLaw := by intro u v y; rw [HybridROMNative.law,PMF.map_comp];rfl
  difference := P.difference

noncomputable def closed := machine (operations P h A)

theorem approximation (u v : G) :
    dist (((closed P h A).run (frame []++P.challenge u v)).map P.read)
      (reduce (solver P h A) u v) ≤ ((2^t%q:ℕ):ℝ)/(2:ℝ)^t :=
  FOElGamalInversion.approximation (operations P h A) u v

theorem uniform : ∃ K d : ℕ,∀ {q t : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
    {g : ZMod q ≃ G} (P : Format g t) (h : ROM.Params) (A : Machine 1),
    (closed P h A).cost ≤ K*(P.cap+1)^2*(t+1)^4*P.prep.cost*
      (h.maxInput+h.outLen+A.cost+1)^d*P.subtract.cost := by
  obtain ⟨K,d,cache⟩ := HybridROMNative.uniform
  obtain ⟨L,outer⟩ := FOElGamalInversion.uniform
  refine ⟨L*K,d,?_⟩
  intro q t _ G _ _ g P h A
  apply (outer (operations P h A)).trans
  change L*(P.cap+1)^2*(t+1)^4*P.prep.cost*(HybridROMNative.machine h A).cost*P.subtract.cost≤_
  calc _ ≤ L*(P.cap+1)^2*(t+1)^4*P.prep.cost*(K*(h.maxInput+h.outLen+A.cost+1)^d)*P.subtract.cost := by
             gcongr;exact cache h A
       _ = _ := by ring
end Foundations.FOElGamalROMSolver
