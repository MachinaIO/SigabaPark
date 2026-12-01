import Definitions.Def_Foundations_DHROMInteractiveScan

open Foundations DHROMInteractiveScan
open SigabaNeo Cslib ROM DHSigncryptionROM DLog DHROMInteractiveLog

/-- An adaptive live DH decision scan recovers the secret whenever a public ROM request contains it at the specified coordinate of the prescribed arity, with zero query-guessing loss. -/
theorem solution {k : ℕ} {α : Type} (h : ROM.Params) (G : GroupDesc) (inj : Function.Injective (fun j : G.Exp => G.elt j.val))
    (e : Fin k → ℕ) (op : Fin k) (a : G.Exp) (arity slot : ℕ) (C : Client k α) :
    let H := DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G e)
    prob (ProbOracleComp.runWith H C (empty,())) (fun r =>
      ∃ pre post : List Word,pre.length=slot ∧ pre.length+1+post.length=arity ∧
        encodeTuple (pre++shared G a.val (e op)::post)∈r.2.1.publicLog) ≤
    prob (ProbOracleComp.runWith H (client op (G.elt a.val) arity slot C) (empty,()))
      (fun r => r.1=some (shared G a.val (e op))) := by
  exact DHROMInteractiveScan.hit h G inj e op a arity slot C
