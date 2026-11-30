import Definitions.Def_Foundations_ElGamalOpeningMachines
import Definitions.Def_Foundations_ElGamalArithmeticSigma
import Definitions.Def_Foundations_ElGamalRangeSigma

/-! # Tape Sigma protocol for represented encrypted multiplication circuits

The witness carries the assignment followed by one auxiliary exponent per
gate. A public statement selects its formula, so costs charge only the
statement representation and the supplied elementary operations. -/
namespace Foundations.EncryptedCircuitMachines
open SigabaNeo LinearSigma LinearSigma.Generic SigmaCircuit
variable {q n m : ℕ} [Fact q.Prime] {G V Y : Type}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V]

def split : Vec q (n+m) →ₗ[ZMod q] Extended q n m where
  toFun x := (fun i => x (Fin.castAdd m i),fun j => x (Fin.natAdd n j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def model (g : G) (F : Y → Formula q n m G V) (xw : Vec q (n+m) ↪ Word)
    (vw : Image G V m ↪ Word) (yw : Y ↪ Word) (desc : Word) :
    Model q (Vec q (n+m)) (Image G V m) Y where
  xword := xw
  vword := vw
  yword := yw
  desc := desc
  linear y := (equations g (F y)).comp split
  target y := target (F y)

theorem language (g : G) (hg : Function.Injective (fun a : ZMod q => a • g))
    (F : Y → Formula q n m G V) (xw vw yw desc) (y : Y) :
    (∃ w, (model g F xw vw yw desc).rel.rel w y) ↔ ∃ x, relation g (F y) x := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, projection g _ hg (split w) hw⟩
  · rintro ⟨x, hx⟩
    let e := extend (F y) x
    refine ⟨Fin.append e.1 e.2, ?_⟩
    change equations g (F y) (split (Fin.append e.1 e.2)) = _
    have h : split (Fin.append e.1 e.2) = e := by
      apply Prod.ext <;> funext i
      · exact Fin.append_left ..
      · exact Fin.append_right ..
    rw [h]
    exact extension g _ x hx

theorem uniform : ∃ C d : ℕ, ∀ {q n m t : ℕ} [Fact q.Prime] {G V Y : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V]
    [Nonempty Y] (g : G) (F : Y → Formula q n m G V) (xw vw yw desc)
    (p : SigmaProtocol.Params) (K : Arithmetic (model g F xw vw yw desc) t p),
    2^p.chalLen ≤ q → (n+m)*q*2^p.secBits ≤ 2^t →
    let R := (model g F xw vw yw desc).rel
    SigmaProtocol.cost (implementation K) ≤ C*(inputSize K+1)^d ∧
    SigmaProtocol.Correct R p (implementation K) ∧ SigmaProtocol.SpecialSound R p (implementation K) ∧
    SigmaProtocol.SpecialSHVZK R p (implementation K) := by
  obtain ⟨C,d,h⟩ := ElGamalOpeningMachines.compiled
  refine ⟨C,d,?_⟩
  intro q n m t _ G V Y _ _ _ _ _ g F xw vw yw desc p K
  exact h _ p K

end Foundations.EncryptedCircuitMachines
