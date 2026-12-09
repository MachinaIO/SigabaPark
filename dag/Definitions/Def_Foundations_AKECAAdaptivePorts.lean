import Definitions.Def_Foundations_AKECAPortMark

/-! # End-to-end CA-event extraction through the native signing and verification ports
The AKE source client forwards registrations on the signing port and checks
incoming candidates on the public-verifier port throughout the adaptive run.
Its terminal forgery distribution agrees with the original one-channel
reduction for both real and effective-key experiments.
-/
namespace Foundations.AKECAAdaptivePorts
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKECAOracle AKECertificateStop
open AKECAProgram AKECAOracleClient

noncomputable def signOnly {α : Type} (p : AKECAProgram.Client α) : AKECAPortMark.Client α :=
  OracleComp.interpret (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
    (fun (q : Fin 1 × W) => ProbOracleComp.query (0,q.2))) p

theorem signOnly_run {α : Type} (g : Config) (pk sk : W) (p : AKECAProgram.Client α) (j : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (signOnly p) j =
      ProbOracleComp.runWith (Signature.signOracle g.a g.CA none sk) p j := by
  rw [signOnly,ProbOracleComp.runWith_interpret_sumHandler]
  congr 1
  funext q log
  rw [ProbOracleComp.runWith_query,AKENativeCA.signing]
  rfl

noncomputable def after (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : Monitor) (mark : Option Cert) : AKECAProgram.Client (W × Monitor) := do
  if mark.isSome then pure ([],(s.1,mark)) else do
    let r ← process g n q s.1.1
    let a ← draw (local_answer g pf ideal s.1.2 r)
    return (a.1,((r.2,a.2),mark))

noncomputable def portStep (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : Monitor) : AKECAPortMark.Client (W × Monitor) := do
  let mark ← AKECAPortMark.saved g q s
  signOnly (after g n pf ideal q s mark)

theorem step (g : Config) (n : ℕ) (pk sk : W) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : Monitor) (log : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (portStep g n pf ideal q s) log=
      ProbOracleComp.runWith (Signature.signOracle g.a g.CA none sk) (inner g n pk pf ideal q s) log := by
  unfold portStep
  rw [ProbOracleComp.runWith_bind,AKECAPortMark.saved_law,PMF.pure_bind,signOnly_run]
  unfold AKECAOracleClient.inner
  rw [ProbOracleComp.runWith_sample_bind,AKEWireCheck.saved_law,PMF.pure_bind]
  rfl

noncomputable def client (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W)
    (s : Base) : AKECAPortMark.Client W := do
  let r ← (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (portStep g n pf ideal)) (A.machine.runOracle A.time input)).run (s,none)
  return (AKECATerminal.submission r.2).1

theorem execution (g : Config) (n : ℕ) (pk sk : W) (pf : Partner) (ideal : Bool) (A : Machine 7)
    (input : W) (s : Base) (log : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (client g n pf ideal A input s) log=
      ProbOracleComp.runWith (Signature.signOracle g.a g.CA none sk)
        (AKECAOracleClient.client g n pk pf ideal A input s) log := by
  unfold client AKECAOracleClient.client
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_run_interpret]
  simp only [StateT.run,step]

noncomputable def program (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7)
    (params header : W) : AKECAPortMark.Client W := do
  match decodeArgs 2 header with
  | some [_,pk] => client g n pf ideal A (encodeTuple [params,pk]) (AKECAExtraction.start pk)
  | _ => return []

def Realizes (g : Config) (B : Machine 2) (P : W → AKECAPortMark.Client W) :=
  ∀ pk sk,(pk,sk)∈(Signature.keyGen g.a g.CA).support →
    B.runWith (AKENativeCA.ports g pk sk) (AKENativeCA.header g pk) [] =
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (P (AKENativeCA.header g pk)) []

theorem charge (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (params : W)
    (B : Machine 2) (realizes : Realizes g B (program g n pf ideal A params))
    (secure : Signature.Secure g.a g.CA) :
    (2:ℝ)^g.a.secBits * prob (AKECAExtraction.observed g n pf ideal A params) (fun r => bad r.2)
      ≤ AKENativeCA.budget g B := by
  have eq : AKENativeCA.game g B=AKECAExtraction.forgery g (AKECAExtraction.reduction g n pf ideal A params) := by
    unfold AKENativeCA.game AKECAExtraction.forgery
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨pk,sk⟩ hk
    rw [realizes pk sk hk]
    have parse : decodeArgs 2 (encodeTuple [Signature.paramsWord g.a,pk])=some [Signature.paramsWord g.a,pk] :=
      CPACipher.decodeArgs_encodeTuple [Signature.paramsWord g.a,pk]
    simp only [program,parse,AKECAExtraction.reduction,AKENativeCA.header,execution]
  have h := AKENativeCA.security g B secure
  rw [prob,AKECAExtraction.win,←eq]
  exact h

end Foundations.AKECAAdaptivePorts
