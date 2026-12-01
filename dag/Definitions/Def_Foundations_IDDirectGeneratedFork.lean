import Definitions.Def_Foundations_IDGeneratedSingle
import Definitions.Def_Foundations_IDDirectGeneratedClient
/-! # Three-channel direct impersonation implies one-way key inversion
Boneh–Shoup, Theorem 19.14. Only special soundness and the public verifier's
laws are used. The original generator supplies the public key in both games.
No witness or honest transcript is supplied to the inverter. -/
namespace Foundations.IDDirectGeneratedFork
open SigabaNeo Cslib SigmaProtocol IDHostCircuit
attribute [local irreducible] IDPublicWitness.build IDDirectSlotPort.machine IDRepeatedHost.real ID.exp IDPublicWitness.oneWay
set_option maxRecDepth 1200
private theorem supported (d : ID.Params) (I : Impl ID.sig) (k : W × W) :
    k∈(ID.gen d (IDDirectPublicViews.protocol I)).support → k∈(ID.gen d I).support := by
  rw [IDDirectPublicViews.keygen];exact id
private theorem same (R : Relation) (d : ID.Params) (I : Impl ID.sig) (y : W → R.Y) (B : Machine) :
    IDPublicWitness.oneWay R d (IDDirectPublicViews.protocol I) y B=IDPublicWitness.oneWay R d I y B := by
  unfold IDPublicWitness.oneWay;rw [IDDirectPublicViews.keygen]
private theorem transport (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 4) (M : Machine)
    (y : W → R.Y) (keep : W → W → W) (D V : PMF Bool)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (sim : ∀ k∈(ID.gen d I).support,M.run (IDRelayGame.input d k.1)=IDTranscript.transcript d I k.1 k.2)
    (eq : (IDRepeatedHost.real 1 d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)=D)
    (out : IDPublicWitness.oneWay R d I y (IDPublicWitness.build 1 R p J d I A M)=V) :
    IDGeneratedSingle.score D p.chalLen ≤ IDGeneratedSingle.gain V := by
  have h := IDGeneratedSingle.single R p J ss d I A M y keep keys laws sim
  exact ((congrArg (fun F => IDGeneratedSingle.score F p.chalLen) eq.symm).le.trans h).trans_eq
    (congrArg IDGeneratedSingle.gain out)
private theorem clientWin (i : Instance) :
    (IDRepeatedHost.real 1 i.d (IDDirectPublicViews.protocol i.I) (client i)).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)=
      (ID.exp i.d i.I ID.Attack.direct i.A).map (fun a => a.2.won) := by
  unfold client;exact IDDirectSlotGame.experiment i.d i.I i.A
private theorem result (i : Instance) (y : W → i.R.Y) :
    IDPublicWitness.oneWay i.R i.d (IDDirectPublicViews.protocol i.I) y
      (IDPublicWitness.build 1 i.R i.p i.J i.d (IDDirectPublicViews.protocol i.I) (client i) (IDDirectPublicViews.sampler i.p.chalLen))=
      IDPublicWitness.oneWay i.R i.d i.I y (machine i) := by
  unfold machine;exact same i.R i.d i.I y _
theorem security (i : Instance) (ss : SpecialSound i.R i.p i.J)
    (y : W → i.R.Y) (keep : W → W → W)
    (keys : ∀ k∈(ID.gen i.d i.I).support,i.R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen k.1
      (keep k.1) (Accepting i.p i.J (y k.1))) :
    let ε := ((ID.exp i.d i.I ID.Attack.direct i.A).map (fun a => a.2.won) true).toReal
    ε^2-ε/2^i.p.chalLen≤(IDPublicWitness.oneWay i.R i.d i.I y (machine i) true).toReal := by
  change IDGeneratedSingle.score ((ID.exp i.d i.I ID.Attack.direct i.A).map (fun a => a.2.won)) i.p.chalLen≤
    IDGeneratedSingle.gain (IDPublicWitness.oneWay i.R i.d i.I y (machine i))
  refine transport i.R i.p i.J ss i.d (IDDirectPublicViews.protocol i.I) (client i) (IDDirectPublicViews.sampler i.p.chalLen)
    y keep _ _ ?_ ?_ ?_ (clientWin i) (result i y)
  · intro k hk;exact keys k (supported i.d i.I k hk)
  · intro k hk;exact IDDirectPublicViews.verifier i.d i.I i.p.chalLen k.1 (keep k.1) (Accepting i.p i.J (y k.1))
      (laws k (supported i.d i.I k hk))
  · intro k hk;exact IDDirectPublicViews.transcript i.d i.I i.p.chalLen k.1 k.2 (keep k.1) (Accepting i.p i.J (y k.1))
      (laws k (supported i.d i.I k hk))
end Foundations.IDDirectGeneratedFork
