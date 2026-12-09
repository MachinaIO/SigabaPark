import Definitions.Def_Foundations_DHDecisionScan

open Foundations SigabaNeo SigabaNeo.Tape Cslib Turing ROM DLog DHSigncryptionROM DHDecisionScan RejectionForward MRoutine

/-- In the ROM static or forward-secret signcryption hybrid, a query log containing the planted coordinate yields the DH secret with probability one, using at most one receiver decision query per entry. Each framed decision call is realized by a six-tape routine with explicit time and state bounds. -/
theorem Foundations.DHDecisionScan.extraction {n : ℕ} (G : GroupDesc) (inj : Function.Injective (fun j : G.Exp => G.elt j.val))
    (exps : Fin n → ℕ) (op : Fin n) (a : G.Exp) (pre post log : List Word)
    (hit : encodeTuple (pre ++ shared G a.val (exps op) :: post) ∈ log) :
    (∃ k ≤ log.length, ProbOracleComp.runWith (host G exps)
      (scan op (G.elt a.val) (fields (pre.length+1+post.length) pre.length log)) 0 =
      PMF.pure (some (shared G a.val (exps op)), k)) ∧
    (∀ (z s : Word) (Q B : ℕ), (encodeTuple [G.elt a.val,z]).length ≤ Q → s.length ≤ B →
      let q := encodeTuple [G.elt a.val,z]
      let R := ThresholdForwardCall.routine op Q 1 B
      Relay.FwdRuns (host G exps) R (Inline.layout (m:=3) q [] s)
        (fun k => PMF.pure (Inline.layout q (test G (exps op) q) s,k+1)) ∧
      R.time ≤ work (prepCount Q 1) (cap Q 1 B) + queryTime Q 1 + work 3 (cap Q 1 B) ∧
      Fintype.card R.State ≤ 60*(prepCount Q 1+3)+12) := by sorry
