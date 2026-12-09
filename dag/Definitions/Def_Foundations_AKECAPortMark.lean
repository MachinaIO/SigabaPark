import Definitions.Def_Foundations_AKENativeCA

/-! # Calling the native CA verifier when the adaptive AKE1 monitor sees a candidate
A canonical peer certificate and a fresh legal payload trigger port one. The
reply updates the stopped host exactly as the original local CA check does;
every path preserves the signing journal, including malformed deliveries.
-/
namespace Foundations.AKECAPortMark
open SigabaNeo Cslib AKEPartner AKEOneFlows AKECAOracle AKECertificateStop

abbrev Client := ProbOracleComp (fun _ : Fin 2 × W => W)

noncomputable def mark (g : Config) (q : Fin 7 × W) (b : Base) : Client (Option Cert) :=
  match AKEWireCheck.candidate q b.1.1 with
  | none => pure none
  | some c =>
    if Signature.IsMsg g.a (payload c.owner) ∧ payload c.owner∉b.1.2.map Prod.fst then do
      let ok ← ProbOracleComp.query (1,encodeTuple [payload c.owner,c.stamp])
      return if ok=[true] then some c else none
    else pure none

theorem law (g : Config) (pk sk : W) (q : Fin 7 × W) (b : Base) (log : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (mark g q b) log=PMF.pure (detect g pk q b,log) := by
  have e := congrArg (PMF.map (fun z => (z,log))) (AKEWireCheck.mark_law g pk q b)
  rw [PMF.pure_map] at e
  rw [←e]
  unfold mark AKEWireCheck.mark
  split
  next h => simp [h,ProbOracleComp.runWith_pure,ProbComp.eval_pure]
  next c eq =>
    simp only [eq]
    split
    · rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,AKENativeCA.verifying,
        ProbComp.eval_bind,AKEWireCheck.verification,PMF.bind_map,PMF.map_bind]
      apply Probability.PMF.bind_congr_on_support
      intro w _
      by_cases acc : w=[true] <;> simp [ProbOracleComp.runWith_pure,ProbComp.eval_pure,acc,encBit]
    · simp [ProbOracleComp.runWith_pure,ProbComp.eval_pure]

noncomputable def saved (g : Config) (q : Fin 7 × W) (s : Monitor) : Client (Option Cert) :=
  match s.2 with | some c => pure (some c) | none => mark g q s.1

theorem saved_law (g : Config) (pk sk : W) (q : Fin 7 × W) (s : Monitor) (log : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (saved g q s) log=
      PMF.pure (s.2.orElse (fun _ => detect g pk q s.1),log) := by
  cases h : s.2 <;> simp [saved,h,law,ProbOracleComp.runWith_pure]

end Foundations.AKECAPortMark
