import Definitions.Def_Foundations_BonehBoyenChallengeCipher

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ChallengeCipher
open SigabaNeo SigabaNeo.Tape.Prog Cslib
open ShamirRoot Cascade.PacketRoute Yao.PrepWriter

theorem Foundations.BonehBoyen.clocked_challenge_cipher (n : ℕ) (kp : KDF.Params) (cp : Cipher.Params) (I : Impl KDF.sig) (E : Impl Cipher.sig)
    (nested : Bool) (x y m : W) (hx : x.length≤n) (hy : y.length≤n) (hm : m.length≤n) :
    (stage n (KDF.paramsWord kp) (Cipher.paramsWord cp) (I.machine .eval) (E.machine .enc) nested).M.run
      (encodeTuple [x,y,m]) =
      (KDF.eval kp I x y).bind fun k => (Cipher.enc cp E k m).map (packet nested x) := by sorry
