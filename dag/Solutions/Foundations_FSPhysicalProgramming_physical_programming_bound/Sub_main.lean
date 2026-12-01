import Definitions.Def_Foundations_FSPhysicalProgramming

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol Probability FiatShamirROMProgramming FSProgrammedOutputTape
open scoped ENNReal
open Foundations.FSPhysicalProgramming

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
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
  classical
  exact FSPhysicalProgramming.local_bound p I h len δ η unpred x y xy s fits approx n N pw hx hy cm rs hh table cap
