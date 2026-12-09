import Definitions.Def_Foundations_BonehBoyenChallengeCipher

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ChallengeCipher
open SigabaNeo SigabaNeo.Tape.Prog Cslib
open ShamirRoot Cascade.PacketRoute Yao.PrepWriter

theorem Foundations.BonehBoyen.bb_ticket_encryption_machine (n : ℕ) (g : Group) (C : Selective.Components) (x y : Pairing.TwistPoint)
    (z : Pairing.Ext) (m : W) (hx : (encodeTuple [g.encTwist x,g.encTwist y]).length≤n)
    (hy : (g.encGT z).length≤n) (hm : m.length≤n) :
    (stage n (KDF.paramsWord C.kp) (Cipher.paramsWord C.cp) (C.kdf.machine .eval)
      (C.cipher.machine .enc) true).M.run (encodeTuple [encodeTuple [g.encTwist x,g.encTwist y],g.encGT z,m]) =
      (Selective.derive g C x y z).bind fun k => (Cipher.enc C.cp C.cipher k m).map
        fun ct => encodeTuple [g.encTwist x,g.encTwist y,ct] := by sorry
