import Definitions.Def_Foundations_BonehBoyenSelectPublic

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SelectPublic
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open ShamirRoot RSAHashWires RSAHashStages

theorem solution (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (a κ w i : F P) (id x y k : Word) (bit : Bool) (legal : IBE.IsId p id) (read : decode id=some i) :
    ((stage P).M.run (encodeTuple (input P i a κ w))).map (fun out => (out,some (i,false))) =
      SelectiveKDF.responder P p C decode κ a w x y k bit (IBE.selSelectOp,id) none :=
  Foundations.BonehBoyen.SelectPublic.selected P p C decode a κ w i id x y k bit legal read
