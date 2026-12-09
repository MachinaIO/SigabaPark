import Definitions.Def_Foundations_IDDirectGeneratedFork

open Foundations
open SigabaNeo Cslib SigmaProtocol IDHostCircuit
open Foundations.IDDirectGeneratedFork

/-- Boneh–Shoup, Theorem 19.14. Only special soundness and the public verifier's laws are used. The original generator supplies the public key in both games. No witness or honest transcript is supplied to the inverter. -/
theorem Foundations.IDDirectGeneratedFork.direct_inversion (i : Instance) (ss : SpecialSound i.R i.p i.J)
    (y : W → i.R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen i.d i.I).support,i.R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen k.1
      (keep k.1) (Accepting i.p i.J (y k.1))) :
    let ε := ((ID.exp i.d i.I ID.Attack.direct i.A).map (fun a => a.2.won) true).toReal
    ε^2-ε/2^i.p.chalLen≤(IDPublicWitness.oneWay i.R i.d i.I y (machine i) true).toReal := by
  sorry
