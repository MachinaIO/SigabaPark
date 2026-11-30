import Definitions.Def_Foundations_SigmaReplayPaid

open SigabaNeo Cslib Foundations
open Foundations.SigmaReplayPaid Foundations.SigmaReplayQueue Foundations.SigmaReplayLoop Foundations.SigmaReplayCutoff Foundations.SigmaShares
open scoped ENNReal

/-- Paid timeout through the compiled interface. -/
theorem solution (B j a K L : ℕ) (R : Machine) (positive : 0<B) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a) (s : State) (hs : Fits B j a s)
    (pay : ∀ t,Fits B j a t → t.flags.headD false=true → 1≤(trial (t.jobs.take j)).map Prod.fst true*L) :
    K*mean ((machine B j a K R).run (framed s)) (fun w => busy (decode (encodeTuple [w]))) ≤ L*(s.flags.count true : ℕ) := by
  exact Foundations.SigmaReplayPaid.timeout B j a K L R positive trial run width s hs pay
