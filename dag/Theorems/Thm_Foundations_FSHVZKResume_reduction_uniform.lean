import Definitions.Def_Foundations_FSHVZKResume

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GlueP ElGamalM GGMHM
open Cascade.PacketRoute Yao.PrepWriter FSHVZKPackets FSCacheTape
open Foundations.FSHVZKResume

theorem Foundations.FSHVZKResume.reduction_uniform  (n : ℕ) (j : Job) (a : ROM.Word) (ha : a.length≤n) (hs : j.2.2.1.length≤n)
    (ht : (wire j.2.2.2.table).length≤n) :
    (FSHVZKResume.machine n).run (MultiTapeTM.frame a++FSHVZKResume.save j)=PMF.pure (encodeTuple [(resume j a).1,wire (resume j a).2.table]) := by sorry
