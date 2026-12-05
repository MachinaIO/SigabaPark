import Definitions.Def_Foundations_OkamotoSessionRetire

namespace Foundations.OkamotoSessionRetire
open SigabaNeo Cslib DLog SigmaActiveFiveGame IDHostCircuit OkamotoSessionReply

theorem native_session_reply (P : ZpParams) (vP : P.Valid) (p : SigmaProtocol.Params) (bound : 2^p.chalLen≤P.q)
    (N T cap j : ℕ) (s : Bank) (H Y c : Word) (hh : H.length=P.width) (hy : Y.length=P.width)
    (a b u v : ZMod P.q) (space : s.length<T) (found : s[j]?=some (some (saved P p H Y a b u v)))
    (fits : (encodeTuple [false::pack s,encodeTuple [unary j,c]]).length≤N)
    (localCap : (encodeTuple [saved P p H Y a b u v,c]).length≤cap) :
    (handler P p N T cap).M.run (encodeTuple [false::pack s,encodeTuple [unary j,c]])=
      PMF.pure (encodeTuple [if c.length=p.chalLen then
        Okamoto.Scalar.pair P (u+a*LinearSigma.challenge P.q c) (v+b*LinearSigma.challenge P.q c) else [],
        false::pack (s.set j none)]) := by
  exact Foundations.OkamotoSessionRetire.live P vP p bound N T cap j s H Y c hh hy a b u v space found fits localCap

end Foundations.OkamotoSessionRetire
