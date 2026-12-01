import Definitions.Def_Foundations_BonehBoyenChallengeCipher

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ChallengeCipher
open SigabaNeo SigabaNeo.Tape.Prog Cslib
open ShamirRoot Cascade.PacketRoute Yao.PrepWriter

theorem solution (n : ℕ) (C : BonehFranklin.Components) (d : BonehFranklin.IndexedSimulator.Ticket)
    (m : W) (hx : d.header.length≤n) (hy : d.target.length≤n) (hm : m.length≤n) :
    (stage n (KDF.paramsWord C.kdfParams) (Cipher.paramsWord C.cipherParams) (C.kdf.machine .eval)
      (C.cipher.machine .enc) false).M.run (encodeTuple [d.header,d.target,m]) =
      BonehFranklin.IndexedSimulator.body d C m :=
  Foundations.BonehBoyen.ChallengeCipher.bf n C d m hx hy hm
