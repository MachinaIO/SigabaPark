import Definitions.Def_Foundations_FDHChallengeCache
import Definitions.Def_Foundations_FDHTargetProcessor
import Definitions.Def_Foundations_FDHTargetEmbedding

/-! # A fixed-public-key selective-target inversion machine for FDH in the ROM
The runtime TDF image occupies the selected private-cache cell. Only that
cell bypasses forward evaluation. The machine neither receives the trapdoor
nor hardwires a challenge image. -/
namespace Foundations.FDHPlantedInverter
open SigabaNeo Cslib ROM FDHNativeRelay FDHROM
noncomputable def processors (h : ROM.Params) (pw pk m : Word) (M : Machine) (T : ℕ) :
    ThresholdGSFlatRelay.Processors := fun o =>
  FDHTargetProcessor.machine (o=1) m (cap h pw pk T) (ports h pw pk M T o)
noncomputable def relay (h : ROM.Params) (pw pk m : Word) (M : Machine) (A : Machine 2) :=
  ThresholdGSFlatRelay.machine (processors h pw pk m M A.time) A h.outLen
noncomputable def simulated (h : ROM.Params) (f : Word → Word) (m : Word)
    (q : Fin 2 × Word) (s : State) := (ROM.hash h true q.2 s).map fun z =>
  (if q.2=m then if isPublic q then z.1 else [] else render h f q z.1,z.2)

theorem native (h : ROM.Params) (pw pk m : Word) (M : Machine) (f : Word → Word)
    (law : ∀ a,a.length≤h.outLen → (M.run (encodeTuple [pw,pk,a])).map StreamCipher.dec1=PMF.pure (f a))
    (A : Machine 2) (input : Word) (s : State) (good : ROMHashImpl.Sized h s) :
    (relay h pw pk m M A).runWith (fun q => ROM.hash h true q.2) input s =
      A.runWith (simulated h f m) input s := by
  let B := cap h pw pk A.time
  let H := ThresholdGSFlatRelay.oracle (processors h pw pk m M A.time) h.outLen (fun q => ROM.hash h true q.2)
  let O := fun (q : Fin 2 × Word) (u : State) => if q.2.length≤A.time then H q u else simulated h f m q u
  have sized (q : Fin 2 × Word) (u : State) (hs : ROMHashImpl.Sized h u) (z : Word × State)
      (hz : z∈(ROM.hash h true q.2 u).support) : z.1.length≤h.outLen ∧ ROMHashImpl.Sized h z.2 := by
    by_cases fit : q.2.length≤h.maxInput
    · obtain ⟨l,ok⟩ := ROMHashImpl.reply_size h true q.2 u fit hs z hz
      exact ⟨l.le,ok⟩
    · simp [ROM.hash,fit] at hz
      subst z;exact ⟨Nat.zero_le _,hs⟩
  have step (q : Fin 2 × Word) (u : State) (ok : ROMHashImpl.Sized h u) (hq : q.2.length≤A.time) :
      H q u=simulated h f m q u := by
    unfold H simulated ThresholdGSFlatRelay.oracle
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨a,v⟩ hv
    have ha := (sized q u ok _ hv).1
    change a.length≤h.outLen at ha
    have ar : a.length≤B := by dsimp [B,cap];omega
    have qr : q.2.length≤B := by dsimp [B,cap];omega
    simp only [processors,List.take_of_length_le ha,Function.comp_apply]
    rw [FDHTargetProcessor.law (decide (q.1=1)) m a q.2 B (ports h pw pk M A.time q.1) ar qr]
    by_cases eq : q.2=m
    · simp [eq,isPublic]
    · simp only [if_neg eq]
      by_cases pub : q.1=1
      · simp only [ports,pub,ite_true]
        rw [FDHImageProcessor.law M pw pk a q.2 B h.maxInput (by dsimp [B,cap];omega) (by dsimp [B,cap];omega) ar qr]
        by_cases fit : q.2.length≤h.maxInput
        · simp only [fit,ite_true,law _ ha,PMF.pure_map,render,isPublic,pub,decide_true]
        · simp [fit,render,isPublic,pub,
            show (fun _ : Word => ([]:Word))=Function.const Word [] from rfl,PMF.map_const]
      · have len : (encodeTuple [a,q.2]).length≤4*B+2 := by simp [GGM.length_encodeTuple'];omega
        simp [ports,pub,ROMKDF.SlotTape.law (4*B+2) 0 [a,q.2] len,render,isPublic,B]
  have keep (q : Fin 2 × Word) (u : State) (ok : ROMHashImpl.Sized h u) (a : Word) (v : State)
      (hv : (a,v)∈(simulated h f m q u).support) : ROMHashImpl.Sized h v := by
    obtain ⟨z,hz,hv⟩ := (PMF.mem_support_map_iff ..).mp hv
    exact (Prod.mk.inj hv).2 ▸ (sized q u ok z hz).2
  have e := ProbOracleComp.runWith_map_state_of_invariant (simulated h f m) O id (ROMHashImpl.Sized h)
    keep (by intro q u ok;by_cases len : q.2.length≤A.time <;> simp [O,len,step q u ok,PMF.map_id] <;> exact PMF.map_id _)
    (A.machine.runOracle A.time input) s good
  rw [relay,ThresholdGSFlatRelay.run]
  apply (agree_calls A input H O (fun q hq => funext fun u => by simp [O,hq]) s).trans
  change (A.runWith (simulated h f m) input s).map id=A.runWith O input s at e
  rw [PMF.map_id] at e
  exact e.symm

noncomputable def inverter (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig)
    (pk m input : Word) (A : Machine 2) (V : ℕ) :=
  let D := FDHChallengeCache.packet h (relay h (TDF.paramsWord p) pk m (i.machine TDF.Alg.eval) A) input m V
  D.andThenLin (ROMKDF.SlotTape.machine A.time 1)

theorem inverts (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (pk m input : Word)
    (A : Machine 2) (V : ℕ) (t : TDF.Instance) (f : Word → Word)
    (law : ∀ a,a.length≤h.outLen → f a∈(TDF.eval p i pk a).support)
    (hm : m.length≤h.maxInput) (hy : t.y.length=h.outLen) (room : (TDF.view p t).length≤V) :
    (inverter h p i pk m input A V).run (TDF.view p t) =
      (A.runWith (simulated h f m) input (FDHChallengeCache.seed m t.y)).bind fun r =>
        (ROMKDF.SlotTape.machine A.time 1).run r.1 := by
  rw [inverter,Machine.run_andThenLin,FDHChallengeCache.challenge _ _ _ _ _ _ _ room hm hy,
    native _ _ _ _ _ f _ _ _ _ (by intro e he;simp [FDHChallengeCache.seed] at he;subst e;exact hy),PMF.bind_map]
  · rfl
  intro a ha
  have e := FDHTDFComponents.eval_point p i pk a (f a) (law a ha)
  simp only [TDF.eval,out1,SigabaNeo.Impl.run,PMF.map_comp] at e
  convert e using 2
  funext w
  simp [StreamCipher.dec1,Function.comp_def,TDF.sig,TDF.Alg.eval,TDF.Alg.keyGen]

end Foundations.FDHPlantedInverter
