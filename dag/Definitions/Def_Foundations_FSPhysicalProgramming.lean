import Definitions.Def_Foundations_FSHonestProofPort
import Definitions.Def_Foundations_FSMixedWidthProof

/-! Statistical programming bound at the physical honest and simulated proof ports.
The observed word includes the proof, table, and public and private query logs. -/
namespace Foundations.FSPhysicalProgramming
open SigabaNeo Cslib ROM SigmaProtocol Probability FiatShamirROMProgramming FSProgrammedOutputTape
open scoped ENNReal

theorem local_bound {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (len : h.outLen=p.chalLen) (δ η : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (x : R.X) (y : R.Y) (xy : R.rel x y) (s : ROM.State)
    (fits : ∀ ts ∈ (commit p I x y).support, (coordinate (R.encY y) ts.1).length ≤ h.maxInput)
    (approx : ∀ c, IsChal p c → CloseTo (honestGiven p I x y c) (simulate p I y c) η)
    (n N : ℕ) (pw : (SigmaProtocol.paramsWord R p).length≤n) (hx : (R.encX x).length≤n)
    (hy : (R.encY y).length≤n) (cm : (I.machine Alg.commit).time≤n)
    (rs : (I.machine Alg.respond).time≤n) (hh : h.outLen≤n) (table : ∀ e∈s.table,e.2.length≤n)
    (cap : (FSMixedWidthProof.input (SigmaProtocol.paramsWord R p) (R.encY y) s).length≤N) :
    CloseTo (((FSHonestProofPort.machine I n).runWith (fun q => ROM.hash h false q.2)
      (FSHonestProofPort.encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y)) s).map packed)
      ((FSStatementSimulator.host (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) N).run
        (FSMixedWidthProof.input (SigmaProtocol.paramsWord R p) (R.encY y) s)) (s.table.length*δ+η) := by
  rw [FSHonestProofPort.complete h p I n x y s pw hx hy cm rs hh table,
      FSMixedWidthProof.law p I n N y pw hy (len ▸ hh) s cap]
  apply CloseTo.map
  apply (programming_step p I h len δ unpred x y xy s (R.encY y) fits).trans
  rw [programmed_transcript,simulated]
  apply CloseTo.bind_right
  intro c hc
  exact (approx c (BitString.length_of_mem_support_uniformList hc)).map _

end Foundations.FSPhysicalProgramming
