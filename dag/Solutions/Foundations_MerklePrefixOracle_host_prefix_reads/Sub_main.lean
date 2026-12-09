import Definitions.Def_Foundations_MerklePrefixOracle

open Foundations Foundations.MerklePrefixOracle SigabaNeo Cslib
open Foundations.Yao.HostPoint (base)

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (w d l B : ℕ)
    (q acc st : W) (hq : q.length≤B) (ha : acc.length≤B) (hs : st.length≤B) :
    Relay.FwdRuns O (batch (d*w) l B (widths w d)) (base q acc st) fun u =>
      ProbOracleComp.runWith O (effects (d*w) l (widths w d) (base q acc st)) u := by
  exact Foundations.MerklePrefixOracle.actual O w d l B q acc st hq ha hs
