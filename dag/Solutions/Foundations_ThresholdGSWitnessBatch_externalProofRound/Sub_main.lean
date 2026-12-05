import Definitions.Def_Foundations_ThresholdGSWitnessBatch

open Foundations Foundations.ThresholdGSWitnessBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter
open ROMStatefulDriver
variable {σ : Type}

theorem solution (Q w B L : ℕ) (O : Fin 1 × ROM.Word → StateT σ PMF ROM.Word)
    (q z qs zs acc : ROM.Word) (s : σ) (hq : q.length=Q) (hz : z.length=w)
    (h : (encodeTuple [encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc],[]]).length ≤ B)
    (room : ∀ y∈(O (0,q) s).support,y.1.length ≤ L ∧
      (encodeTuple [y.1,MultiTapeTM.frame z,qs,zs,acc]).length ≤ B) :
    port Q w B L O (1,[]) (encodeTuple [q++qs,MultiTapeTM.frame z++zs,acc],s) =
      (O (0,q) s).map fun y => ([],encodeTuple [qs,zs,acc++MultiTapeTM.frame (encodeTuple [z,y.1])],y.2) := by
  exact Foundations.ThresholdGSWitnessBatch.roundLaw Q w B L O q z qs zs acc s hq hz h room
