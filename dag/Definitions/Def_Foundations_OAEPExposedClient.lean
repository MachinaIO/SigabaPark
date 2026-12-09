import Definitions.Def_Foundations_OAEPRelayExposure
import Definitions.Def_Foundations_OAEPLazyPublic

/-! Run the trapdoor-free three-port CCA continuation with all internal and
external mask calls exposed to the same public relay. This retains both
the actual adversary output and the cache and query log of its execution. -/
namespace Foundations.OAEPExposedClient
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPPlusROM
open OAEPGuardedGame OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
open scoped ENNReal

noncomputable def execute (sa : Bool) (w : Widths) (F : Word → Word) (A : Machine 3) (b : Bool) (arg : Word) :=
  OAEPRelayExposure.replay (params w) empty
    (compile (OAEPLazyPublic.service sa w F b) (A.machine.runOracle A.time arg) ([],[]))

theorem law (sa : Bool) (w : Widths) (F : Word → Word) (A : Machine 3) (b : Bool) (arg : Word) :
    OAEPLazyPublic.game sa w F A b arg =
      (execute sa w F A b arg).map (fun z => z.1.1) := by
  let p := params w
  let svc := OAEPLazyPublic.service sa w F b
  let P := compile svc (A.machine.runOracle A.time arg) ([],[])
  have layered := run_lazy p svc (A.machine.runOracle A.time arg) ([],[]) empty
  have raw := OAEPChallengeReadHit.output p empty P
  have relay := OAEPRelayExposure.journal p empty P
  have visible := congrArg (PMF.map (fun z : (Word × OAEPLazyPublic.Journal) × ROM.Table × Finset Word => z.1.1)) relay
  have reads := congrArg (PMF.map Prod.fst) raw
  have outputs := congrArg (PMF.map Prod.fst) layered
  simp only [PMF.map_comp,Function.comp_def] at outputs reads visible
  exact outputs.symm.trans (reads.trans visible)
theorem plus (w : Widths) (D : Trapdoor) (hc : TDF.Correct D.t D.impl)
    (domain : ∀ k∈(TDF.keyGen D.t D.impl).support,TDF.samp D.t D.impl k.1=uniformWord (w.msg+w.tag+w.seed))
    (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => (execute false w (forward D k.1) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1])).map (fun z => z.1.1))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  simpa only [law] using OAEPLazyPublic.plus w D hc domain A b

theorem rsa (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t L : ℕ) (positive : 0<L)
    (margin : ∀ pq∈RSA.primePairs rp.primeBits rp.e,(2*L+1)*(m+t)≤L*(pq.1*pq.2).size)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        (execute true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t]))).map (fun z => z.1.1))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  simpa only [law] using OAEPLazyPublic.rsa rp keys m t L positive margin A b
end Foundations.OAEPExposedClient
