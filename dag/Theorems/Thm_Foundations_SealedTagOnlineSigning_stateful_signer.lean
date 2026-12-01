import Definitions.Def_Foundations_SealedTagOnlineSigning

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open Foundations.SealedTagOnlineSigning

theorem Foundations.SealedTagOnlineSigning.stateful_signer (p : MAC.Params) (I : Impl MAC.sig) (k : W) (B j : ℕ)
    (A : Machine 1) (x : W) (log : List (W × W)) :
    let M := SealedTagSigningGate.machine p B j
    let R := (I.machine MAC.Alg.sign).time
    (machine p B j R A).cost≤KeyedMachineRelay.overhead M A.time M.time R*A.cost ∧
    (machine p B j R A).runWith (MAC.signOracle p I k) x log=A.runWith (oracle M (MAC.signOracle p I k)) x log := by
  sorry
