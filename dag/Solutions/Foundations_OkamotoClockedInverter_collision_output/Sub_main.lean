import Definitions.Def_Foundations_OkamotoClockedInverter

namespace Foundations.OkamotoClockedInverter
open SigabaNeo SigabaNeo.Tape.Prog Cslib DLog SchnorrM SchnorrM.SchnorrImpl SigmaShares
open RSAHashStages RSAHashWires ShamirRoot GQTape OkamotoCollisionTape

theorem _root_.solution (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h a b c d : ZMod P.q) (ne : b≠d) :
    let zw := encodeTuple [sc P c,sc P d]
    let key := OkamotoSampledFork.packet P v h (a,b)
    let gate := seq (route [pairLen P,keyLen P,P.width] (factors P)) (solve P v)
    gate.M.run (encodeTuple [zw,key,P.elt h.val])=PMF.pure (encodeTuple [sc P ((a-c)/(d-b))]) := by
  apply collision <;> assumption

end Foundations.OkamotoClockedInverter
