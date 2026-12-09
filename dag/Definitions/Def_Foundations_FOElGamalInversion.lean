import Definitions.Def_Foundations_FOScalarROM
import Definitions.Def_Foundations_SigmaVectorContinuation

/-! # FO ElGamal one-way inversion from CDH (Boneh–Shoup §12.6.2)
On public u,v sample a masked group element y, run the supplied inverter
for ciphertext (v,y), then subtract its answer from the saved y. The
implementation can operate on any encoded group with the costed public
multiplication-by-generator and subtraction operations below. -/
namespace Foundations.FOElGamalInversion
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic Turing.MultiTapeTM
variable {q : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
variable (g : ZMod q ≃ G)
abbrev Solver (G : Type) := G → G → G → PMF G
noncomputable def reduce (A : Solver G) (u v : G) :=
  (uniformOfFintype G).bind fun y => (A u v y).map (fun guess => y-guess)

theorem ideal (A : Solver G) (u v w : G) :
    reduce A u v = (uniformOfFintype G).bind fun x =>
      (A u v (w+x)).map (fun guess => w+x-guess) := by
  let next := fun y => (A u v y).map (fun guess => y-guess)
  change (uniformOfFintype G).bind next = _
  conv_lhs => rw [←uniformOfFintype_map_equiv (Equiv.addLeft w),PMF.bind_map]
  rfl

structure Ops (g : ZMod q ≃ G) (A : Solver G) (t : ℕ) where
  cap : ℕ
  challenge : G → G → Word
  solverInput : G → G → G → Word
  element : G → Word
  read : Word → G
  prep : Machine
  attack : Machine
  subtract : Machine
  challengeFits : ∀ u v,(frame []++challenge u v).length ≤ cap
  fits : ∀ u v y,(frame (solverInput u v y)++element y).length ≤ cap
  prepare : ∀ u v (bits : Word),bits.length=t →
    let y := g (FOScalarROM.read q bits)
    prep.run (frame bits++challenge u v)=PMF.pure (frame (solverInput u v y)++element y)
  attackLaw : ∀ u v y,(attack.run (solverInput u v y)).map read=A u v y
  difference : ∀ y raw,(subtract.run (frame raw++element y)).map read=PMF.pure (y-read raw)

variable {g} {A : Solver G} {t : ℕ} (P : Ops g A t)
noncomputable def machine := (Carry.onFirst (bits t) P.cap).andThenLin
  (P.prep.andThenLin ((Carry.onFirst P.attack P.cap).andThenLin P.subtract))

theorem law (u v : G) :
    ((machine P).run (frame []++P.challenge u v)).map P.read =
    (SigmaScalarDraw.residue q t).bind fun r => (A u v (g r)).map (fun guess => g r-guess) := by
  rw [← FOScalarROM.scalar_law,PMF.bind_map,machine,Machine.run_andThenLin,
    Carry.run_onFirst _ _ _ _ (P.challengeFits ..),bits_run,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have len := BitString.length_of_mem_support_uniformList hw
  simp only [Function.comp_apply,Machine.run_andThenLin,P.prepare u v w len,PMF.pure_bind,
    Carry.run_onFirst _ _ _ _ (P.fits ..),PMF.bind_map,PMF.map_bind,P.difference,PMF.bind_pure_comp]
  rw [←P.attackLaw,PMF.map_comp]
  rfl

theorem approximation (u v : G) :
    dist (((machine P).run (frame []++P.challenge u v)).map P.read) (reduce A u v) ≤
    ((2^t%q:ℕ):ℝ)/(2:ℝ)^t := by
  rw [law,reduce,←uniformOfFintype_map_equiv g,PMF.bind_map]
  apply (dist_bind_le ..).trans
  simpa [SigmaScalarDraw.residue] using dist_map_natCast_uniformOfFintype_le (2^t) q

theorem uniform : ∃ K : ℕ, ∀ {q t : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
    {g : ZMod q ≃ G} {A : Solver G} (P : Ops g A t),
    (machine P).cost ≤ K*(P.cap+1)^2*(t+1)^4*P.prep.cost*P.attack.cost*P.subtract.cost := by
  refine ⟨500000^3*15921404^2*TDFExchange.routeK,?_⟩
  intro q t _ G _ _ g A P
  have b := Machine.cost_andThenLin_le_mul (Carry.onFirst (bits t) P.cap) (P.prep.andThenLin ((Carry.onFirst P.attack P.cap).andThenLin P.subtract))
  have c := Machine.cost_andThenLin_le_mul P.prep ((Carry.onFirst P.attack P.cap).andThenLin P.subtract)
  have d := Machine.cost_andThenLin_le_mul (Carry.onFirst P.attack P.cap) P.subtract
  have f : Carry.onFirstFactor P.cap ≤ 15921404*(P.cap+1) := by unfold Carry.onFirstFactor;omega
  unfold machine
  apply b.trans
  calc _ ≤ 500000*(15921404*(P.cap+1)*(TDFExchange.routeK*(t+1)^4))*
            (500000*P.prep.cost*(500000*(15921404*(P.cap+1)*P.attack.cost)*P.subtract.cost)) := by
            gcongr
            · exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul f (bits_cost t))
            · apply c.trans; gcongr; apply d.trans;gcongr
              exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_right _ f)
       _ = _ := by ring
end Foundations.FOElGamalInversion
