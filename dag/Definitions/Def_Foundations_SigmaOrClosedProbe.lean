import Definitions.Def_Foundations_SigmaOrClosedSecurity
import Definitions.Def_Foundations_SigmaOrClosedPlantGame
import Definitions.Def_Foundations_SigmaConcurrent

/-! On the native OR implementation, a concurrent probe cannot see which
of two independently generated valid keys supplied the witness. The probe
may start and answer sessions in any order. -/
namespace Foundations.SigmaOrClosedProbe
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaOrClosedABI

variable {R : Relation} {p : Params} {A : Interface}

noncomputable abbrev J (R : Relation) (p : Params) (A : Interface) :=
  implementation A A (paramsWord (relation R R) p) p.chalLen

theorem independent (a : Branch R p A) (hs : SpecialHVZK R p A.impl) :
    WitnessIndependent (relation R R) p (J R p A) := by
  have h := SigmaOrClosedSecurity.hvzk a a hs hs
  intro B y x x' hx hx'
  exact SigmaConcurrent.run_eq p _ x y h x' hx hx' (B.machine.runOracle B.time
    (encodeTuple [paramsWord (relation R R) p,(relation R R).encY y])) [] (by simp)

theorem hidden (a : Branch R p A) (hs : SpecialHVZK R p A.impl) (B : Machine 2)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2) (b : Bool) :
    let probe := fun x y => wiOutput (relation R R) p (J R p A) B x y
    SigmaOrActive.coins keys probe b=SigmaOrActive.coins keys probe false := by
  intro probe
  have wi (l r : R.X × R.Y) (hl : R.rel l.1 l.2) (hr : R.rel r.1 r.2) :
      probe (.inl l.1) (l.2,r.2)=probe (.inr r.1) (l.2,r.2) :=
    independent a hs B _ _ _ hl hr
  cases b with
  | false => rfl
  | true =>
    simp only [SigmaOrActive.coins,PMF.bind_map,Function.comp_def,SigmaOrActive.start,
      SigmaOrActive.place,ite_true,Bool.false_eq_true,ite_false]
    conv_lhs => rw [PMF.bind_comm]
    apply RSATDF.MachAssembly.bind_congr_support
    intro l hl
    apply RSATDF.MachAssembly.bind_congr_support
    intro r hr
    rw [wi r l (valid r hr) (valid l hl)]

/-- Honest random-side inversion for the typed final impersonation strategy,
with its initial state supplied by the actual concurrent OR-prover experiment. -/
theorem inversion {C T Z : Type} [AddCommGroup C] [Fintype C] [DecidableEq C]
    (P : SigmaCompose.Protocol C R.X R.Y T Z) (sound : P.Sound)
    (rel : ∀ x y,P.rel x y ↔ R.rel x y)
    (a : Branch R p A) (hs : SpecialHVZK R p A.impl) (B : Machine 2)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2)
    (att : SigmaOrActive.Attack C R.Y T Z (List Bool)) :
    let probe := fun x y => wiOutput (relation R R) p (J R p A) B x y
    let D := (Probability.PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe)
    let ε := (Probability.Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) att) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P att keys probe true).toReal := by
  intro probe D ε
  apply SigmaOrActive.honest_inversion
  · exact sound
  · intro k hk;exact (rel _ _).mpr (valid k hk)
  · intro l r hl hr
    exact independent a hs B _ _ _ ((rel _ _).mp hl) ((rel _ _).mp hr)

end Foundations.SigmaOrClosedProbe
