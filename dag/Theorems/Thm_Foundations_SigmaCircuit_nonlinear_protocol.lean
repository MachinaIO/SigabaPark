import Definitions.Def_Foundations_SigmaCircuit

open Cslib Foundations.SigmaCircuit Cslib.Crypto.Protocols.SigmaProtocol
variable {q n m : ℕ} [Fact q.Prime] {G V : Type} [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V] {C : Type} (g : G) (ι : C ↪ ZMod q)

/-- Section 20.2.1. The constructed protocol for any finite system of encrypted-input multiplication gates has completeness, special soundness and special HVZK in the actual public group. -/
theorem Foundations.SigmaCircuit.nonlinear_protocol (hg : Function.Injective (fun a : ZMod q => a • g)) :
    let P := protocol (n:=n) (m:=m) (V:=V) g ι
    let R := fun x F => relation g F x
    let ex := fun y t c z d w => (linearExtract ι y t c z d w : Extended q n m).1
    let sim := linearSimulate (equations g) target ι
    P.Complete R ∧ P.SpecialSoundness R ex ∧ P.SpecialHVZK R sim := by
  sorry
