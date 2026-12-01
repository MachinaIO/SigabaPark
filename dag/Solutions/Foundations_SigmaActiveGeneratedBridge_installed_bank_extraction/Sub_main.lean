import Definitions.Def_Foundations_SigmaActiveGeneratedBridge

open Classical
open Foundations
open SigabaNeo Cslib SigmaProtocol SigmaActiveFiveInstall
open Foundations.SigmaActiveGeneratedBridge

/-- The adversary runs against the original active identification oracle. An installed prover bank reduces its winning event to the direct game at each generated key. The one-slot extractor records the raw verifier query and checks it with the Sigma verifier. Its input consists solely of the public key. -/
theorem solution (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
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
  exact Foundations.SigmaActiveGeneratedBridge.extraction R p J ss d I A v N M valid initial bank y keep keys verifier
