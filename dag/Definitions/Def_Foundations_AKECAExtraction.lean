import Definitions.Def_Foundations_AKECAOracleClient

/-! # Certificate-origin reduction for both full AKE1 experiments
From the CA public input the one-channel client runs the AKE adversary and
returns one candidate signature. With actual CA key generation, signing,
terminal verification and ordinary EUF-CMA freshness, its winning probability
equals the probability of a fresh verified incoming certificate in the full
monitored AKE execution. The domain premise covers unrestricted registration
and incoming payloads through the adversary's clock.
-/
namespace Foundations.AKECAExtraction
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKECAProgram AKEClockDomains

def start (pk : W) : Base := ((⟨(pk,[]),[],[],[],0,[]⟩,[]),[])

noncomputable def reduction (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (params header : W) : Client W := do
  match decodeArgs 2 header with
  | some [_,pk] => AKECAOracleClient.client g n pk pf ideal A (encodeTuple [params,pk]) (start pk)
  | _ => return []

noncomputable def forgery (g : Config) (B : W → Client W) : PMF Signature.Outcome :=
  (Signature.keyGen g.a g.CA).bind fun keys =>
    (ProbOracleComp.runWith (Signature.signOracle g.a g.CA none keys.2)
      (B (encodeTuple [Signature.paramsWord g.a,keys.1])) []).bind (AKECATerminal.terminal g keys.1)

noncomputable def observed (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W) :=
  (Signature.keyGen g.a g.CA).bind fun keys =>
    A.runWith (handler g n keys.1 (Signature.signOracle g.a g.CA none keys.2) pf ideal false)
      (encodeTuple [params,keys.1]) (start keys.1,none)

theorem game (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W)
    (cover : Covers g.a.msgLens (certBound g A.time)) :
    (observed g n pf ideal A params).map Prod.fst=
      experiment (driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  rw [←AKECAInteraction.experiment_eq g n pf A cover]
  unfold observed
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro keys _
  unfold experiment
  simp only [external,PMF.pure_bind]
  have e := congrArg (PMF.map Prod.fst) (erase g n keys.1 (Signature.signOracle g.a g.CA none keys.2)
    pf ideal A (encodeTuple [params,keys.1]) (start keys.1))
  rw [PMF.map_comp] at e
  exact e.symm

theorem win (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W) :
    (observed g n pf ideal A params).toOuterMeasure {r | bad r.2}=
      (forgery g (reduction g n pf ideal A params)).toOuterMeasure {o | Signature.Wins g.a o} := by
  unfold observed forgery
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_congr;intro keys
  have parse : decodeArgs 2 (encodeTuple [Signature.paramsWord g.a,keys.1])=some [Signature.paramsWord g.a,keys.1] :=
    CPACipher.decodeArgs_encodeTuple [Signature.paramsWord g.a,keys.1]
  simp only [reduction,parse]
  rw [show ([] : Journal)=(start keys.1).1.2 from rfl,AKECAOracleClient.client_run,PMF.bind_map]
  rw [AKECATerminal.probability]
  rfl

end Foundations.AKECAExtraction
