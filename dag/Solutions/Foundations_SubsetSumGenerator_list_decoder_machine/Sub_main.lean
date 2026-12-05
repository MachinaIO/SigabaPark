import Definitions.Def_Foundations_SubsetSumListMachine

open Foundations SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Cslib.BitString Cslib.Crypto.GoldreichLevin Turing SubsetSumVerifyTape SubsetSumProjection

theorem solution {w n q k : ℕ} [NeZero q] (hw : 2*q≤2^w) (a : Weights n q) (t : ZMod q)
    (P : List Bool → Bool) (masks : Fin k → BitString n) :
    let rs := List.ofFn (fun j => List.ofFn (masks j))
    (SubsetSumListMachine.machine w n q k).run (MultiTapeTM.frame (SubsetSumBallots.ballots P n k rs).flatten ++
      (toBits w t.val ++ weights w a)) =
      PMF.pure (List.ofFn (checkCandidates (BitString.SubsetSum.hash a) t
        (candidateList (fun x => P (List.ofFn x)) masks))) ∧
    (SubsetSumListMachine.machine w n q k).cost ≤ SubsetSumListMachine.budget w n k := by
  exact ⟨SubsetSumListMachine.law hw a t P masks,SubsetSumListMachine.cost ..⟩
