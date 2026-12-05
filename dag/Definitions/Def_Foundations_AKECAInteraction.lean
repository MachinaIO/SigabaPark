import Definitions.Def_Foundations_AKECAPublicSteps
import Definitions.Def_Foundations_AKEGameProjection

/-! # The AKE1 game with an external certificate signing oracle
A public-key-only driver serves both registration ports from the same signing
oracle and preserves its journal across all seven adaptive ports. For any
adversary A, the CA must cover all lengths through certBound g A.time. Under
that condition both complete experiments have the original output distribution.
-/
namespace Foundations.AKECAInteraction
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKECAOracle AKECAPublicSteps

abbrev Host := State × Journal
def restore (ask : W) (h : Host) := setKey ask h.1

noncomputable def external (g : Config) (n : ℕ) (pk : W) (O : Oracle) : Driver Host where
  init := PMF.pure (⟨(pk,[]),[],[],[],0,[]⟩,[])
  publicInput h := h.1.authority.1
  publicLog h := h.1.log
  clock h := h.1.ticks
  exposure h := AKEOneSessions.exposure h.1
  step q h :=
    let s := {h.1 with ticks:=h.1.ticks+1}
    if q.1=0 then reg g O q.2 (hide s) h.2 else
    if q.1=1 then corruptAt O q.2 (hide s) h.2 else
    (AKEOneSessions.step g n q (hide h.1)).map fun r => (r.1,(r.2,h.2))

private theorem kept (g : Config) (q : W) (s : State) :
    (register g q s).map (project s.authority.2)=register g q s ∧
    (malicious g q s).map (project s.authority.2)=malicious g q s := by
  constructor
  · unfold register
    split
    · simp [rejected,project,setKey]
    · simp only [PMF.map_bind]
      congr 1; funext ek; congr 1; funext vk
      rw [PMF.map_comp];rfl
  · unfold malicious
    repeat' first | split | rfl | simp only [rejected,PMF.pure_map,PMF.map_comp]

theorem external_step (g : Config) (n : ℕ) (pk ask : W) (A : Machine 7)
    (cover : Covers g.a.msgLens (certBound g A.time)) (q : Fin 7 × W) (hq : q.2.length≤A.time)
    (h : Host) :
    ((external g n pk (Signature.signOracle g.a g.CA none ask)).step q h).map
        (fun r => (r.1,restore ask r.2))=(driver g n).step q (restore ask h) := by
  let s := {restore ask h with ticks:=h.1.ticks+1}
  have projectTwice : (fun r : Event × State => project ask (r.1,hide r.2))=project ask := rfl
  by_cases a : q.1=0
  · have eq := congrArg (PMF.map (project ask)) (honest_register g A cover q.2 s h.2 hq)
    simp only [PMF.map_comp,Function.comp_def,projectTwice] at eq
    simp only [external,a,ite_true,driver,step]
    exact eq.trans ((kept g q.2 s).1)
  · by_cases b : q.1=1
    · have eq := congrArg (PMF.map (project ask)) (corrupt_register g A cover q.2 s h.2 hq)
      simp only [PMF.map_comp,Function.comp_def,projectTwice] at eq
      simp only [external,a,b,ite_false,ite_true,driver,step]
      exact eq.trans ((kept g q.2 s).2)
    · simp only [external,a,b,ite_false,PMF.map_comp,Function.comp_def]
      exact session_step ask g n q (hide h.1) a b

theorem experiment_eq (g : Config) (n : ℕ) (pf : Partner) (A : Machine 7)
    (cover : Covers g.a.msgLens (certBound g A.time)) (params : W) (ideal : Bool) :
    (Signature.keyGen g.a g.CA).bind (fun keys =>
      experiment (external g n keys.1 (Signature.signOracle g.a g.CA none keys.2)) pf
        (uniformWord g.keyLen) static ideal A params)=
      experiment (driver g n) pf (uniformWord g.keyLen) static ideal A params := by
  unfold experiment
  change _=((Signature.keyGen g.a g.CA).map _).bind _
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro keys _
  let d := external g n keys.1 (Signature.signOracle g.a g.CA none keys.2)
  let h : Host := (⟨(keys.1,[]),[],[],[],0,[]⟩,[])
  have eq := AKEGameProjection.whole d (driver g n) (restore keys.2) pf (uniformWord g.keyLen)
    static ideal A (encodeTuple [params,keys.1]) h []
    (external_step g n keys.1 keys.2 A cover) (by intro _;exact ⟨rfl,rfl,rfl⟩)
  have result := congrArg (PMF.map Prod.fst) eq
  rw [PMF.map_comp] at result
  simp only [external,PMF.pure_bind,Function.comp_def]
  exact result

end Foundations.AKECAInteraction
