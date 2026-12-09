import Definitions.Def_Foundations_OAEPOriginalCompletion
/-! Guarded OAEP's original lazy game interpreted against a single eager
bit table. Decryption applies the public-image and byte-format guards
before reading either masking port, and public queries share the table. -/
namespace Foundations.OAEPGuardedCompletion
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPJournalInterpreter OAEPTDFPublicSearch

def ask (tag : Bool) (n : ℕ) (w : Word) : Script Word :=
  List.take n <$> ProbOracleComp.query (false,tag::w)
def padding (f : Format) (m r : Word) : Script Word := do
  let g ← ask false f.z r
  let v := OTP.xorWord (OAEPData.block f.z f.digest m) g
  let a ← ask true f.h v
  return OAEPData.word f.h f.z (OTP.xorWord r a,v)
def reading (f : Format) (x : OAEPMaskingROM.Pair) : Script (Option Word) := do
  let a ← ask true f.h x.2
  let r := OTP.xorWord x.1 a
  let g ← ask false f.z r
  return OAEPData.read f.z f.digest (OTP.xorWord x.2 g)
noncomputable def fresh (f : Format) (F : Word → Word) (m : Word) : Script Word := do
  let r ← ProbOracleComp.sample (OAEPSharedPorts.bits f.h)
  return F (←padding f m r)
def opened (f : Format) (F I : Word → Word) (y : Word) : Script (Option Word) :=
  if F (I y)=y then
    match OAEPData.split f.h f.z (I y) with
    | some c => reading f c
    | none => pure none
  else pure none

theorem raw_call (f : Format) (a : Bool) (n : ℕ) (x : Word) (s : ROM.State) :
    lazyRun (OAEPMaskingROM.params f.h f.z) (ask a n x) s=
      OAEPMaskingROM.call (OAEPMaskingROM.params f.h f.z) a n x s := by
  simp [lazyRun,ask,OAEPMaskingROM.call,OAEPMaskingROM.code];rfl

theorem fresh_law (f : Format) (D : Trapdoor) (pk m : Word) (s : ROM.State) :
    lazyRun (OAEPMaskingROM.params f.h f.z) (fresh f (forward D pk) m) s=encrypt f D pk m s := by
  simp only [lazyRun,fresh,padding,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
    OAEPSharedPorts.bits_law,ProbOracleComp.runWith_pure,PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_apply]
  simp only [encrypt,OAEPMaskingROM.pad,StateT.lift,StateT.bind,StateT.pure,bind,pure,
    forward_law,PMF.bind_bind,PMF.pure_bind,←raw_call,lazyRun,Function.comp_def]

theorem opened_law (f : Format) (D : Trapdoor) (pk sk y : Word) (s : ROM.State) :
    lazyRun (OAEPMaskingROM.params f.h f.z) (opened f (forward D pk) (inverse D sk) y) s=
      decrypt f D pk sk y s := by
  simp only [decrypt,StateT.lift,StateT.bind,StateT.pure,bind,pure,inverse_law,forward_law,
    PMF.bind_bind,PMF.pure_bind]
  unfold opened
  by_cases image : forward D pk (inverse D sk y)=y <;> simp only [image,ne_eq,not_true_eq_false,
    not_false_eq_true,ite_false,ite_true]
  · cases eq : OAEPData.split f.h f.z (inverse D sk y) with
    | none => rfl
    | some c =>
      simp only [reading,lazyRun,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure]
      simp only [OAEPMaskingROM.unpad,StateT.bind,StateT.pure,bind,pure,PMF.bind_bind,PMF.pure_bind,
        ←raw_call,lazyRun]
  · rfl

noncomputable def service (f : Format) (F I : Word → Word) (b : Bool)
    (q : Fin 3 × Word) (seen : List Word) : Script (Word × List Word) :=
  if q.1=2 then (fun z => (z,seen)) <$> ProbOracleComp.query (true,q.2)
  else if q.1=0 then
    match decodeArgs 2 q.2 with
    | some [m,n] => if decide (OAEPData.valid f.z f.digest m) && decide (OAEPData.valid f.z f.digest n) &&
        decide (m.length=n.length) then (fun y => (y,y::seen)) <$> fresh f F (if b then n else m)
      else pure ([],seen)
    | _ => pure ([],seen)
  else if q.2∈seen then pure ([],seen)
  else (fun m => (PKE.encResult m,seen)) <$> opened f F I q.2

theorem services (f : Format) (D : Trapdoor) (pk sk : Word) (b : Bool) :
    layered (OAEPMaskingROM.params f.h f.z) (service f (forward D pk) (inverse D sk) b)=
      fun q => Fin.lastCases (liftGame (ROM.hash (OAEPMaskingROM.params f.h f.z) true q.2))
        (fun i => scheme (fun m => decide (OAEPData.valid f.z f.digest m))
          (encrypt f D pk) (decrypt f D pk sk) b (i,q.2)) q.1 := by
  funext q st;obtain ⟨op,req⟩ := q;obtain ⟨seen,t⟩ := st
  let valid := fun m => decide (OAEPData.valid f.z f.digest m)
  fin_cases op
  · change (lazyRun _ (service _ _ _ _ (0,req) seen) t).map pack=
        scheme valid (encrypt f D pk) (decrypt f D pk sk) b (0,req) (seen,t)
    simp only [service,scheme,PKE.encOp,show (0:Fin 3)≠2 by decide,ite_false,ite_true,valid]
    generalize decodeArgs 2 req=args
    match args with
    | some [m,n] =>
      by_cases ok : (decide (OAEPData.valid f.z f.digest m) && decide (OAEPData.valid f.z f.digest n) && decide (m.length=n.length))=true
      · simp only [ok,ite_true,lazyRun,ProbOracleComp.runWith_map,PMF.map_comp];rw [←fresh_law];rfl
      · simp [ok,lazyRun,pack]
    | none | some [] | some [_] | some (_::_::_::_) => simp [lazyRun,pack]
  · change (lazyRun _ (service _ _ _ _ (1,req) seen) t).map pack=
        scheme valid (encrypt f D pk) (decrypt f D pk sk) b (1,req) (seen,t)
    by_cases replay : req∈seen <;> simp [service,scheme,PKE.encOp,replay,lazyRun,pack,
      PMF.map_comp,←opened_law] <;> rfl
  · change (lazyRun _ (service _ _ _ _ (2,req) seen) t).map pack=
        liftGame (ROM.hash (OAEPMaskingROM.params f.h f.z) true req) (seen,t)
    simp [service,lazyRun,pack,liftGame,PMF.map_comp];rfl

theorem original (f : Format) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    let p := OAEPMaskingROM.params f.h f.z
    (OAEPGuardedGame.game f D A b).map (fun z => (z.1,z.2.1)) =
      (TDF.keyGen D.t D.impl).bind fun k =>
        (Probability.PMF.pi (fun _ : OAEPBoundedEager.Key p.maxInput =>
          Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind fun t =>
          A.runWith (fun q s => eager p t (service f (forward D k.1) (inverse D k.2) b q s))
            (encodeTuple [TDF.paramsWord D.t,unary f.h,unary f.z,f.digest,k.1]) [] := by
  intro p
  unfold OAEPGuardedGame.game
  rw [PMF.map_bind];apply Probability.PMF.bind_congr_on_support;intro k _
  unfold ROM.runAdversary;rw [←services]
  exact adaptive p _ (A.machine.runOracle A.time _) []
end Foundations.OAEPGuardedCompletion
