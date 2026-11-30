import Definitions.Def_Foundations_FSMultiReplay

open Foundations SigabaNeo Cslib
open Foundations.DLog Foundations.ROM Foundations.SigmaProtocol Foundations.FSMultiReplay Cslib.OracleComp
open scoped ENNReal

theorem solution {m : ℕ} (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (coins fuel secret : ℕ) (hc : 2^p.chalLen ≤ P.q) (fs : Fin m → FSElGamalBatch.Fork P)
    (resume : Fin m → Word → PMF (Option Word))
    (first : ∀ i, IsChal p (fs i).c ∧ Accepting (R := Schnorr.rel P) p
      (SchnorrM.SchnorrImpl.impl P p coins) (fs i).v (fs i).t (fs i).c (fs i).z)
    (named : ∀ i d w, some w ∈ (resume i d).support →
      Accepting (R := Schnorr.rel P) p (SchnorrM.SchnorrImpl.impl P p coins) (fs i).v (fs i).t d w)
    (mem : (fun i => some ((fs i).d,some (fs i).w)) ∈
      (evalWith (fun i => row p.chalLen (resume i)) (batch (fun i => (fs i).c) fuel)).support) :
    FSElGamalBatch.batch P p coins (Schnorr.gen P ^ secret) (List.ofFn fs) =
      PMF.pure ((List.ofFn fs).map (FSElGamalBatch.decrypt P secret)) := by
  exact FSMultiReplay.decrypt_on_success P hv p coins fuel secret hc fs resume first named mem
