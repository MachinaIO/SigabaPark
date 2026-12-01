import Definitions.Def_Foundations_AKEOnlineCPAClient

/-! Effective-key postprocessing commutes with the masked seven-channel
client. At any adaptive stopping point, its next-channel simulation law
can fail due to an unregistered journal index or ambiguous complementary
credential only with birthday probability. -/
namespace Foundations.AKEOnlineClientGame
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineCipherHybrid AKEOnlinePublicJournal AKEOnlinePortHybrid AKEOnlineCPAClient

abbrev Full := Raw × List Record
def erase (T j : ℕ) (s : Full) := (expose T j s.1,s.2)
def project (T j : ℕ) (r : W × Full) := (r.1,erase T j r.2)

private noncomputable def finish {S : Type} (d : Driver S) (pf : Partner) (K : PMF W) (ideal : Bool)
    (rs : List Record) (r : Event × S) :=
  match r.1.finished with
  | none => PMF.pure (r.1.output,r.2,rs)
  | some i => if ideal then (pf.machine.run (d.publicLog r.2)).bind fun code =>
      let cls := classification code
      (effective K static (d.exposure r.2) rs i (d.clock r.2) cls).map fun key =>
        (encodeResult r.1.output i.peer key,r.2,⟨i,cls,key⟩::rs)
    else PMF.pure (encodeResult r.1.output i.peer (some i.actual),r.2,rs)

theorem transition (g : Scheme) (T n j : ℕ) (hj : j≤T) (side : Bool) (k : Keys) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Full) (domain : g.keyLen∈g.cipher.msgLens) (target : At T j s.1.1 k)
    (registered : AKEOnlineRegisteredJournal.Good s.1) (unique : determines false s.1.1.registry) :
    (deliver (AKETicketUserHybrid.driver g T n (AKETicketRecipientPort.stageIndex j side))
      pf (uniformWord g.keyLen) static ideal q s).map (project T j)=
    deliver (AKEOnlineCPAClient.driver g T n j (AKETicketCPA.oracle g k side)) pf (uniformWord g.keyLen)
      static ideal q (erase T j s) := by
  let src := AKETicketUserHybrid.driver g T n (AKETicketRecipientPort.stageIndex j side)
  let dst := AKEOnlineCPAClient.driver g T n j (AKETicketCPA.oracle g k side)
  change ((src.step q s.1).bind (finish src pf _ ideal s.2)).map (project T j)=
    (dst.step q (expose T j s.1)).bind (finish dst pf _ ideal s.2)
  rw [PMF.map_bind,show dst.step q (expose T j s.1)=_ from
    (AKEOnlineCPAClient.step g T n j hj side k q s.1 domain target registered unique).symm,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  cases f : r.1.finished with
  | none => simp [finish,f,output,project,erase]
  | some i =>
    cases ideal
    · simp [finish,f,output,project,erase]
    · simp only [finish,f,ite_true,PMF.map_bind,PMF.map_comp,output,Function.comp_apply]
      apply Probability.PMF.bind_congr_on_support
      intro code _
      rfl

def ambiguous (mac : Bool) (s : Raw) := ¬determines mac s.1.registry ∨ ¬ AKEOnlineRegisteredJournal.Good s

theorem stopping (g : Scheme) (n stage : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (params : W) :
    (A.runWith (AKEOnlineAdaptiveEnrollment.original g A.time n stage pf ideal)
      (encodeTuple [params,[]]) ((({},[]),[]) : Full)).toOuterMeasure {z | ambiguous mac z.2.1} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^(AKEOnlineAdaptiveEnrollment.width g (!mac))) := by
  let H := AKEOnlineAdaptiveEnrollment.original g A.time n stage pf ideal
  let w := encodeTuple [params,[]]
  let μ := A.runWith H w ((({},[]),[]) : Full)
  apply le_trans _ (AKEOnlineRosterInvariant.ambiguity g n stage pf ideal mac A params)
  change μ.toOuterMeasure _ ≤ μ.toOuterMeasure _
  apply PMF.toOuterMeasure_mono
  intro z hz
  rcases hz.1 with bad|bad
  · exact bad
  · exact (bad (AKEOnlineRegisteredJournal.reachable g A.time n stage pf ideal A w z hz.2)).elim

end Foundations.AKEOnlineClientGame
