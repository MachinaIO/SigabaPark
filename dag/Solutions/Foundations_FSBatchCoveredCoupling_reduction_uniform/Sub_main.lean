import Definitions.Def_Foundations_FSBatchCoveredCoupling

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol DLog FSMixedDecrypt FSBatchTraceExecution FSBatchHashTrace FSElGamalResponse
open FSCCAReplayRecords FSElGamalPublicBatch FSCCASaved Probability
open scoped ENNReal
open Foundations.FSBatchCoveredCoupling

theorem solution (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (hv : P.Valid) (n coins secret : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (u : Schnorr.Stmt P) (key : (u.val : ZMod P.p)=Schnorr.gen P^secret)
    {m k : ℕ} (x : Fin m → Word) (s : ROM.State) (sz : ROMHashImpl.Sized h s)
    (frames : Fin k → Option Fr) (v : Fin k → Record)
    (src : ∀ i,v i∈(sample h pp I b (FSElGamalResponse.select P) ((Schnorr.rel P).encY u) n (some (List.ofFn x)) (frames i)).support)
    (noMiss : ∀ i,missed (v i)=false)
    (fits : ∀ i t,parse P (x i)=some t → ∀ c,checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true →
      (point P ((Schnorr.rel P).encY u) t).length≤h.maxInput)
    (origin : ∀ i t,parse P (x i)=some t → ∀ c,checks P ((Schnorr.rel P).encY t.v) t.t c t.z=true →
      (t.v.val : ZMod P.p)≠1 → s.table.lookup (point P ((Schnorr.rel P).encY u) t)=some c →
      ∃ j fr,frames j=some fr ∧ fr.1.1.2=point P ((Schnorr.rel P).encY u) t ∧ fr.2=c) :
    CloseTo (FSMixedDecrypt.run P h u (fun t _ => PMF.pure (plain P secret t)) (List.ofFn x) s)
      (FSMixedDecrypt.run P h u (recover P p coins u (List.ofFn v)) (List.ofFn x) s) (m*(1/2^p.chalLen)) := by
  apply FSBatchCoveredCoupling.bound <;> assumption
