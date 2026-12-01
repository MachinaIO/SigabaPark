import Definitions.Def_Foundations_AKECAProgram
import Definitions.Def_Foundations_AKECATerminal
import Definitions.Def_Foundations_AKEWireCheck

/-! # A single signing-oracle client for the stopped AKE1 game
The client runs the original seven-channel adversary, handles each session
operation locally, and saves the first fresh verified certificate. Private
coins also serve the partner and ideal key computation. The extracted client
receives only the authority public key and access to the signing channel.
-/
namespace Foundations.AKECAOracleClient
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction
open AKECertificateStop AKECAProgram

noncomputable def answer (g : Config) (pf : Partner) (ideal : Bool) (rs : List Record)
    (r : Event × Host) : PMF (W × List Record) :=
  match r.1.finished with
  | none => PMF.pure (r.1.output,rs)
  | some i => if ideal then
      (pf.machine.run r.2.1.log).bind fun w =>
        let c := classification w
        (effective (uniformWord g.keyLen) static (exposure r.2.1) rs i r.2.1.ticks c).map fun key =>
          (encodeResult r.1.output i.peer key,⟨i,c,key⟩::rs)
    else PMF.pure (encodeResult r.1.output i.peer (some i.actual),rs)

theorem local_answer (g : Config) (pf : Partner) (ideal : Bool) (rs : List Record) (r : Event × Host) :
    AKEPrivateCoins.Local (answer g pf ideal rs r) := by
  unfold answer
  split
  · apply AKEPrivateCoins.ret
  · split
    · apply AKEPrivateCoins.bind (AKEPrivateCoins.machine ..)
      intro w
      exact AKEPrivateCoins.map (AKEPrivateCoins.effective_key ..) _
    · apply AKEPrivateCoins.ret

theorem routed (g : Config) (n : ℕ) (pk : W) (O : Oracle) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (b : Base) :
    route g n pk O pf ideal q b=((external g n pk O).step q b.1).bind fun r =>
      (answer g pf ideal b.2 r).map (fun a => (a.1,r.2,a.2)) := by
  unfold route deliver
  apply Probability.PMF.bind_congr_on_support
  intro r _
  cases h : r.1.finished with
  | none => simp [answer,h]
  | some i => cases ideal <;> simp [answer,h,external,PMF.map_bind,PMF.map_comp,Function.comp_def]

noncomputable def inner (g : Config) (n : ℕ) (pk : W) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Monitor) : Client (W × Monitor) := do
  let mark ← ProbOracleComp.sample (AKEWireCheck.saved g pk q s)
  if mark.isSome then pure ([],(s.1,mark)) else do
    let r ← process g n q s.1.1
    let a ← draw (local_answer g pf ideal s.1.2 r)
    return (a.1,((r.2,a.2),mark))

theorem inner_run (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Monitor) :
    let O := Signature.signOracle g.a g.CA none ask
    ProbOracleComp.runWith O (inner g n pk pf ideal q s) s.1.1.2=
      (handler g n pk O pf ideal true q s).map (fun z => (z,z.2.1.1.2)) := by
  dsimp only
  unfold handler inner
  rw [ProbOracleComp.runWith_sample_bind,AKEWireCheck.saved_law,PMF.pure_bind]
  simp only [Bool.true_and]
  split
  · simp [ProbOracleComp.runWith_pure]
  · rw [process_bind g n pk ask,PMF.map_comp,routed,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro r _
    rw [draw_bind,PMF.map_comp,←PMF.bind_pure_comp]
    rfl

noncomputable def client (g : Config) (n : ℕ) (pk : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) : Client W := do
  let r ← (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (inner g n pk pf ideal)) (A.machine.runOracle A.time input)).run (s,none)
  return (AKECATerminal.submission r.2).1

theorem client_run (g : Config) (n : ℕ) (pk ask : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    let O := Signature.signOracle g.a g.CA none ask
    ProbOracleComp.runWith O (client g n pk pf ideal A input s) s.1.2 =
      (A.runWith (handler g n pk O pf ideal true) input (s,none)).map (fun r => AKECATerminal.submission r.2) := by
  dsimp only
  let O := Signature.signOracle g.a g.CA none ask
  let H := handler g n pk O pf ideal true
  let state := fun (t : Monitor) => (t,t.1.1.2)
  let joint := fun (q : Fin 7 × W) (u : Monitor × Journal) =>
    (ProbOracleComp.runWith O (inner g n pk pf ideal q u.1) u.2).map (fun z => (z.1.1,z.1.2,z.2))
  have step (q : Fin 7 × W) (t : Monitor) : joint q (state t)=(H q t).map (fun r => (r.1,state r.2)) := by
    unfold joint state H O
    rw [inner_run,PMF.map_comp];rfl
  have whole := Relay.runWith_stateMap _ joint state step (A.machine.runOracle A.time input) (s,none)
  unfold client
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_run_interpret]
  change ((ProbOracleComp.runWith joint _ (state (s,none))).map _).bind _=_
  rw [whole,PMF.map_comp,PMF.bind_map,←PMF.bind_pure_comp]
  rfl

end Foundations.AKECAOracleClient
