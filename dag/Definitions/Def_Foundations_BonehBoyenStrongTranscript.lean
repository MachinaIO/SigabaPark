import Definitions.Def_Foundations_BonehBoyenAdaptivePolynomial
import Definitions.Def_Foundations_CPACipher

/-! # Master, adaptive signing, and final-coordinate reads in SG
The experiment spends one function read on the master coordinate, at most Q
on the signing port, and one on the candidate forgery. The last read makes the
fresh-nonce collision visible jointly with the entire adversarial transcript.
-/
namespace Foundations.BonehBoyen.StrongTranscript
open SigabaNeo Cslib
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def signing (p : Signature.Params) (Q : ℕ) (a β : F)
    (read : Word → F) (encode : F × F → Word) (q : AdaptiveForgery.Port) (l : AdaptiveForgery.Journal) :
    ProbOracleComp (AdaptivePolynomial.Reply F) (Word × AdaptiveForgery.Journal) :=
  if Signature.IsMsg p q.2 ∧ l.length<Q then
    let m := read q.2
    let save := fun r => let w := encode (sgSign a β m r); (w,l++[(q.2,w)])
    if a=m then pure (save β) else save <$> ProbOracleComp.query m
  else pure ([],l)

noncomputable def game (p : Signature.Params) (Q : ℕ) (a : F)
    (read : Word → F) (encode : F × F → Word) (pk : F → Word) (A : Machine 1) :
    ProbOracleComp (AdaptivePolynomial.Reply F) (F × Word × AdaptiveForgery.Journal × Option F) := do
  let β ← ProbOracleComp.query a
  let P := A.machine.runOracle A.time (encodeTuple [Signature.paramsWord p,pk β])
  let z ← (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (signing p Q a β read encode)) P).run []
  match decodeArgs 2 z.1 with
  | some [m,_] =>
    let r ← ProbOracleComp.query (read m)
    return (β,z.1,z.2,some r)
  | _ => return (β,z.1,z.2,none)

theorem interpolation (p : Signature.Params) (Q : ℕ) (a : F)
    (read : Word → F) (encode : F × F → Word) (pk : F → Word) (A : Machine 1) :
    let P := game p Q a read encode pk A
    (Probability.PMF.uniformOfFintype (Fin (Q+2) → F)).bind (fun cs =>
      ProbOracleComp.runWith (AdaptivePolynomial.lookup (Q+2) (fun x => evalPoly x (List.ofFn cs))) P []) =
    (Probability.PMF.uniformOfFintype (F → F)).bind (fun f =>
      ProbOracleComp.runWith (AdaptivePolynomial.lookup (Q+2) f) P []) :=
  AdaptivePolynomial.adaptive .. 

end Foundations.BonehBoyen.StrongTranscript
