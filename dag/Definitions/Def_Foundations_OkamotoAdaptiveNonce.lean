import Definitions.Def_Foundations_OkamotoClosedKeyError
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-! Finite-clock Okamoto nonce replacement against a concurrent adaptive
prober, retaining the entire table of private states in the comparison. -/
namespace Foundations.OkamotoAdaptiveNonce
open SigabaNeo Cslib Cslib.Probability DLog Okamoto
open scoped ENNReal
abbrev F (P : ZpParams) := ZMod P.q
abbrev W := List Bool
noncomputable def error (q t : ℕ) := ENNReal.ofReal (((2^t%q : ℕ):ℝ)/(2^t : ℕ))

noncomputable def idealPair (q : ℕ) [NeZero q] :=
  let U := Probability.PMF.uniformOfFintype (ZMod q)
  U.bind fun a => U.map fun b => (a,b)

theorem pair_close (q t : ℕ) [NeZero q] :
    CloseTo (drawPair q t) (idealPair q) (error q t+error q t) := by
  let U := Probability.PMF.uniformOfFintype (ZMod q)
  let D := LinearSigma.draw q t
  have single : CloseTo D U (error q t) :=
    Probability.closeTo_of_dist_le_ofReal (Probability.PMF.dist_map_natCast_uniformOfFintype_le (2^t) q)
  exact (single.bind_left (fun a => D.map fun b => (a,b))).trans
    (CloseTo.bind_right U (fun a _ => single.map (a,·)))

variable (P : ZpParams) (hv : P.Valid) (h : F P) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
variable (x : F P × F P) (y : F P)

noncomputable def ideal (q : Fin 2 × W) (ss : List (Option W)) : PMF (W × List (Option W)) := by
  letI := Schnorr.fact_q hv
  exact if q.1=0 then (idealPair P.q).map fun r =>
    (encodeTuple [unary ss.length,(model P hv h).vword ((model P hv h).linear y r)], ss++[some ((model P hv h).xword r)])
    else SigmaProtocol.wiOracle (rel P hv h) p I x y q ss

theorem step (t : ℕ) (hl : ProtocolLaws P hv h p t I) (q : Fin 2 × W) (ss : List (Option W)) :
    CloseTo (SigmaProtocol.wiOracle (rel P hv h) p I x y q ss) (ideal P hv h p I x y q ss)
      (error P.q t+error P.q t) := by
  letI := Schnorr.fact_q hv
  by_cases eq : q.1=0
  · rw [SigmaProtocol.wiOracle,if_pos eq,hl.commit,PMF.map_comp,ideal,if_pos eq]
    exact (pair_close P.q t).map _
  · simp only [ideal,eq,ite_false]
    intro E;exact le_self_add

theorem run (t : ℕ) (hl : ProtocolLaws P hv h p t I) (A : Machine 2) (input : W) (ss : List (Option W)) :
    CloseTo (A.runWith (SigmaProtocol.wiOracle (rel P hv h) p I x y) input ss)
      (A.runWith (ideal P hv h p I x y) input ss) (A.time*(error P.q t+error P.q t)) := by
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  apply hb.closeTo_runWith
  intro q s
  cases q with
  | inl m => intro E;simp
  | inr q => simpa using step P hv h p I x y t hl q s

end Foundations.OkamotoAdaptiveNonce
