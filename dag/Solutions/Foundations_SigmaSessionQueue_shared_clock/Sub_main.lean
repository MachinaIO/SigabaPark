import Definitions.Def_Foundations_SigmaSessionQueue

open SigabaNeo Cslib Foundations
open Foundations.SigmaShares Foundations.SigmaReplayQueue Foundations.SigmaReplayLoop Foundations.SigmaReplayCutoff Foundations.SigmaSessionCoupling Foundations.SigmaSessionQueue
open scoped ENNReal

/-- A single clock has timeout probability at most twice the number of sessions divided by its replay budget under the marginal selection and rerun bounds. -/
theorem solution {S : Type} (B j a K N : ℕ) (hp : 0<B) (hn : 0<N) (hk : K≤N)
    (R : Machine) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a)
    (D : PMF S) (selected : S → Fin B → Option Wd)
    (wide : ∀ s∈D.support,∀ w∈slots (selected s),w.length=j)
    (proposal : Fin B → PMF Wd) (rate : Wd → ℝ)
    (nonneg : ∀ w,0≤rate w)
    (mass : ∀ i w,(D.map (fun s => selected s i)) (some w)≤proposal i w*ENNReal.ofReal (rate w))
    (hit : ∀ w,rate w-1/(N:ℝ)≤((trial w).map Prod.fst true).toReal) :
    K*mean (D.bind (fun s => (machine B j a K R).run (framed (load B j a (slots (selected s))))))
      (fun w => busy (decode (encodeTuple [w]))) ≤ 2*B := by
  exact Foundations.SigmaSessionQueue.sharp B j a K N hp hn hk R trial run width D selected wide proposal rate nonneg mass hit
