import Definitions.Def_Foundations_FSLoggedHashPort

open Foundations
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open ElGamalM
open Foundations.FSLoggedHashPort

theorem solution  (b : Bool) (h : ROM.Params) (m N : ℕ) (x : ROM.Word) (s : ROM.State)
    (fit : (packet x s).length≤N) (entries : s.table.length≤m) (width : h.outLen≤N) :
    (machine b h m N).M.run (packet x s)=(ROM.hash h b x s).map (fun r => packet r.1 r.2) := by
  classical
  exact FSLoggedHashPort.apply_hash b h m N x s fit entries width
