import Definitions.Def_Foundations_OAEPTranscriptSearch
/-! Both positive checksum paddings use one shared lazy ROM for the
public simulation, including its decryption search and replay cache. -/
namespace Foundations.OAEPLazyPublic
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPJournalInterpreter OAEPSharedPorts OAEPSharedScripts
open OAEPChecksumTables OAEPPublicLedgerGame OAEPTranscriptSearch
open scoped ENNReal
abbrev Journal := List Word × List Word
noncomputable def service (sa : Bool) (w : Widths) (F : Word → Word) (b : Bool)
    (q : Fin 3 × Word) (s : Journal) : Script (Word × Journal) :=
  if q.1=2 then do
    let ans ← ProbOracleComp.query (true,q.2)
    return (ans,s.1,if tagged q.2 then q.2::s.2 else s.2)
  else if q.1=0 then match decodeArgs 2 q.2 with
    | some [m,n] => if m.length=w.msg ∧ n.length=w.msg then do
        let y ← fresh sa w F (if b then n else m)
        return (y,y::s.1,s.2)
      else pure ([],s)
    | _ => pure ([],s)
  else if q.2∈s.1 then pure ([],s)
  else do
    let m ← scan sa w F q.2 (s.2.filterMap (OAEPChecksumSearch.splitKey sa w))
    return (PKE.encResult m,s)

def journal (sa : Bool) (w : Widths) (a t : Table w) (F : Word → Word) (s : Ledger) : Journal :=
  (OAEPPlantedReplay.images sa (g sa w a) (h w a) (OAEPExposureLedger.checksum w t) F s.1,s.2)

private theorem bindE {α β : Type} (p : ROM.Params) (t : ETable p) (x : Script α) (f : α → Script β) :
    eager p t (x >>= f)=(eager p t x).bind (fun a => eager p t (f a)) := by
  simp [eager,OracleComp.interpret_bind,Probability.PMF.monad_bind_eq_bind]
private theorem mapE {α β : Type} (p : ROM.Params) (t : ETable p) (f : α → β) (x : Script α) :
    eager p t (f <$> x)=(eager p t x).map f := OracleComp.interpret_map ..
private theorem retE {α : Type} (p : ROM.Params) (t : ETable p) (x : α) :
    eager p t (pure x)=PMF.pure x := rfl

theorem port (sa : Bool) (w : Widths) (a t : Table w) (F : Word → Word) (b : Bool)
    (q : Fin 3 × Word) (s : Ledger) :
    ((publicPort sa w t (g sa w a) (h w a) F (OAEPHonestChecks.rawAt w a) b q s).map
      (fun z => (z.1,journal sa w a t F z.2))) =
      eager (params w) (mix w a t) (service sa w F b q (journal sa w a t F s)) := by
  unfold publicPort service
  split
  · have rawEq : raw (params w) (mix w a t) q.2=OAEPHonestChecks.rawAt w (mix w a t) q.2 := rfl
    simp only [bindE,eager,ProbOracleComp.query,OracleComp.interpret_query,OracleComp.sumHandler,
      OracleComp.interpret_pure,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
      PMF.pure_map,PMF.pure_bind,rawEq,raw_mix]
    by_cases z : tagged q.2 <;> by_cases fit : q.2.length≤(params w).maxInput <;>
      simp [hashPort,journal,z,fit,OracleComp.interpret_bind,OracleComp.interpret_query,
        OracleComp.interpret_pure,OracleComp.sumHandler,Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure,rawEq,raw_mix,OAEPHonestChecks.rawAt] <;>
      simp [mix,OAEPBoundedEager.code_key,z]

  split
  · generalize decodeArgs 2 q.2=args
    match args with
    | some [m,n] =>
      by_cases ok : m.length=w.msg ∧ n.length=w.msg
      · simp only [ok,and_self,ite_true,bindE,fresh_e,retE,PMF.bind_map,PMF.map_comp,PMF.map]
        simp only [PMF.bind_bind,Function.comp_def,PMF.pure_bind]
        apply Probability.PMF.bind_congr_on_support;intro r hr
        rw [mask_word sa w a t r (if b then n else m) (BitString.length_of_mem_support_uniformList hr)
          (by split <;> simp_all)]
        rfl
      · simp [ok,retE]
    | none | some [] | some [_] | some (_::_::_::_) => simp [retE]
  · by_cases replay : q.2∈(journal sa w a t F s).1
    · change q.2∈OAEPPlantedReplay.images sa _ _ _ _ s.1 at replay
      simp [journal,replay,retE]
    · change q.2∉OAEPPlantedReplay.images sa _ _ _ _ s.1 at replay
      simp [journal,replay,bindE,mapE,public_law,retE]

noncomputable def game (sa : Bool) (w : Widths) (F : Word → Word) (A : Machine 3) (b : Bool) (arg : Word) :=
  (A.runWith (layered (params w) (service sa w F b)) arg (([],[]),ROM.empty)).map Prod.fst

theorem law (sa : Bool) (w : Widths) (F : Word → Word) (A : Machine 3) (b : Bool) (arg : Word) :
    OAEPOriginalPublic.publicGame sa w F A b arg=game sa w F A b arg := by
  let svc := service sa w F b
  let obs := fun t : Table w => (A.runWith (fun q s => eager (params w) t (svc q s)) arg ([],[])).map Prod.fst
  have lazyEq : game sa w F A b arg=(tables w).bind obs := by
    have h := congrArg (PMF.map Prod.fst)
      (OAEPJournalInterpreter.adaptive (params w) svc (A.machine.runOracle A.time arg) ([],[]))
    rw [PMF.map_comp,PMF.map_bind] at h
    apply h.trans
    apply Probability.PMF.bind_congr_on_support;intro t _;rfl
  rw [lazyEq,←joint w obs]
  unfold OAEPOriginalPublic.publicGame
  apply Probability.PMF.bind_congr_on_support;intro a _
  apply Probability.PMF.bind_congr_on_support;intro t _
  have eq := ProbOracleComp.runWith_map_state
    (publicPort sa w t (g sa w a) (h w a) F (OAEPHonestChecks.rawAt w a) b)
    (fun q s => eager (params w) (mix w a t) (service sa w F b q s)) (journal sa w a t F) (port sa w a t F b)
    (A.machine.runOracle A.time arg) ([],[])
  have h := congrArg (PMF.map Prod.fst) eq
  rw [PMF.map_comp] at h
  exact h
open OAEPGuardedGame OAEPTDFPublicSearch SAEPPlusRSA SAEPOriginalCompletion
theorem plus (w : Widths) (D : Trapdoor) (hc : TDF.Correct D.t D.impl)
    (domain : ∀ k∈(TDF.keyGen D.t D.impl).support,TDF.samp D.t D.impl k.1=uniformWord (w.msg+w.tag+w.seed))
    (A : Machine 3) (b : Bool) :
    CloseTo ((OAEPPlusROM.game w D A b).map Prod.fst)
      ((TDF.keyGen D.t D.impl).bind fun k => OAEPLazyPublic.game false w (forward D k.1) A b
        (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]))
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  simpa only [law] using OAEPOriginalPublic.plus w D hc domain A b

theorem rsa (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t L : ℕ) (positive : 0<L)
    (margin : ∀ pq∈RSA.primePairs rp.primeBits rp.e,(2*L+1)*(m+t)≤L*(pq.1*pq.2).size)
    (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        OAEPLazyPublic.game true (widths N m t) (image N rp.e) A b
          (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  simpa only [law] using OAEPOriginalPublic.rsa_margin rp keys m t L positive margin A b
end Foundations.OAEPLazyPublic
