import Definitions.Def_Foundations_IDDirectGeneratedFork
import Definitions.Def_Foundations_IDDirectGeneratedPrice
import Definitions.Def_Foundations_SigmaOrInstalledWin

/-! # Generated-key five-channel impersonation and native witness extraction
The adversary runs against the original active identification oracle. An installed
prover bank reduces its winning event to the direct game at each generated key.
The one-slot extractor records the raw verifier query and checks it with the
Sigma verifier. Its input consists solely of the public key. -/
namespace Foundations.SigmaActiveGeneratedBridge
open SigabaNeo Cslib SigmaProtocol SigmaActiveFiveInstall
set_option maxRecDepth 4096
abbrev Word := List Bool
noncomputable def client (A : Machine 5) (v : SigmaActiveFive.Parts) (N L : ℕ) :=
  SigmaActiveFive.machine v N L A (false,[])
attribute [local irreducible] client IDDirectGeneratedFork.machine

theorem exchange (d : ID.Params) (I : Impl ID.sig) (A : Machine 5) (v : SigmaActiveFive.Parts)
    (N : ℕ) (M : Machine) (valid : Word → Word → Prop)
    (initial : ∀ k∈(ID.gen d I).support,valid k.2 [])
    (bank : ∀ k∈(ID.gen d I).support,BankLaws v A.time N (IDRelayGame.replyLimit I M)
      (SigmaActiveFiveCap.proc A.time d I k.2) (valid k.2)) :
    (ID.exp d I .direct (client A v N (IDRelayGame.replyLimit I M))).map (fun a => a.2.won) =
      (ID.exp d I .active A).map (fun a => a.2.won) := by
  unfold ID.exp
  rw [PMF.map_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  unfold client
  exact SigmaOrPublicForkEvent.installed d I M k.1 k.2 A v N (valid k.2) (initial k hk) (bank k hk)

private theorem transfer (i : IDDirectGeneratedFork.Instance) (ss : SpecialSound i.R i.p i.J)
    (y : Word → i.R.Y) (keep : Word → Word → Word)
    (keys : ∀ k∈(ID.gen i.d i.I).support,i.R.encY (y k.1)=k.1)
    (laws : ∀ k∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen k.1
      (keep k.1) (Accepting i.p i.J (y k.1)))
    (D : PMF Bool) (same : (ID.exp i.d i.I .direct i.A).map (fun a => a.2.won)=D) :
    (D true).toReal^2-(D true).toReal/2^i.p.chalLen ≤
      (IDPublicWitness.oneWay i.R i.d i.I y (IDDirectGeneratedFork.machine i) true).toReal := by
  subst D
  exact IDDirectGeneratedFork.security i ss y keep keys laws

open Classical in
theorem extraction (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 5) (v : SigmaActiveFive.Parts)
    (N : ℕ) (M : Machine) (valid : Word → Word → Prop)
    (initial : ∀ k∈(ID.gen d I).support,valid k.2 [])
    (bank : ∀ k∈(ID.gen d I).support,BankLaws v A.time N (IDRelayGame.replyLimit I M)
      (SigmaActiveFiveCap.proc A.time d I k.2) (valid k.2))
    (y : Word → R.Y) (keep : Word → Word → Word)
    (keys : ∀ k∈(ID.gen d I).support,R.encY (y k.1)=k.1)
    (verifier : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1
      (keep k.1) (Accepting p J (y k.1))) :
    let i : IDDirectGeneratedFork.Instance := ⟨R,p,J,d,I,client A v N (IDRelayGame.replyLimit I M)⟩
    let ε := ((ID.exp d I .active A).map (fun a => a.2.won) true).toReal
    ε^2-ε/2^p.chalLen ≤ (IDPublicWitness.oneWay R d I y (IDDirectGeneratedFork.machine i) true).toReal := by
  intro i ε
  exact transfer i ss y keep keys verifier _ (exchange d I A v N M valid initial bank)
end Foundations.SigmaActiveGeneratedBridge
