import Definitions.Def_Foundations_FSPacketBudgets

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP MerkleBounds
open Cascade.PacketRoute Yao.PrepWriter ShamirRoot
open Foundations.FSPacketBudgets

theorem Foundations.FSPacketBudgets.reduction_uniform  : ∃ C d : ℕ,∀ (r ℓ n : ℕ), (FSForkController.machine r ℓ n).bound≤C*(r+ℓ+n+1)^d := by sorry
