import Definitions.Def_Foundations_OkamotoSessionReply
import Definitions.Def_Foundations_SigmaOrRawLive

namespace Foundations.OkamotoSessionRetire
open SigabaNeo Cslib DLog SigmaActiveFiveGame IDHostCircuit OkamotoSessionReply
def args (N T : ℕ) : SigmaOrRawIndex.Args := ⟨N,T,[]⟩
noncomputable def handler (P : ZpParams) (p : SigmaProtocol.Params) (N T cap : ℕ) :=
  SigmaOrRawAnswer.stage (args N T) (stage P p cap).M
theorem live (P : ZpParams) (vP : P.Valid) (p : SigmaProtocol.Params) (bound : 2^p.chalLen≤P.q)
    (N T cap j : ℕ) (s : Bank) (H Y c : Word) (hh : H.length=P.width) (hy : Y.length=P.width)
    (a b u v : ZMod P.q) (space : s.length<T) (found : s[j]?=some (some (saved P p H Y a b u v)))
    (fits : (encodeTuple [false::pack s,encodeTuple [unary j,c]]).length≤N)
    (localCap : (encodeTuple [saved P p H Y a b u v,c]).length≤cap) :
    (handler P p N T cap).M.run (encodeTuple [false::pack s,encodeTuple [unary j,c]])=
      PMF.pure (encodeTuple [if c.length=p.chalLen then
        Okamoto.Scalar.pair P (u+a*LinearSigma.challenge P.q c) (v+b*LinearSigma.challenge P.q c) else [],
        false::pack (s.set j none)]) := by
  have h := SigmaOrRawLive.live (args N T) (stage P p cap).M s j c _ fits space found
  simp only [args,List.nil_append] at h
  rw [handler,args,h,OkamotoSessionReply.run P vP p bound cap H Y c hh hy a b u v localCap,PMF.pure_map]
  simp [nth_tuple,List.getD]
end Foundations.OkamotoSessionRetire
