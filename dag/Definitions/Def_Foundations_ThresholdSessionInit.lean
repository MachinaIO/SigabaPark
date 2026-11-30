import Definitions.Def_Foundations_ThresholdPublicKeyPort
import Definitions.Def_Foundations_ThresholdPaddedPort

/-! # Initializing the shared session layout on every driver query -/
namespace Foundations.ThresholdSessionInit
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MRoutine EtMR ElGamalM GGMHM GlueP
open GenericThresholdSig (Word Key)
open ThresholdSetupPacket (fresh table)

def embedded (pre post : Word) (skip cap : ℕ) (q : Word) :=
  pre ++ (q.drop skip).take cap ++ post

def initP (pre post : Word) (skip cap : ℕ) : Prog 42 :=
  .prim (.clear 2) ⨾ ThresholdPublicKeyPort.program pre post skip cap ⨾ .prim (.clear 3)

theorem shape (pre post : Word) (skip cap : ℕ) : (initP pre post skip cap).LoopFree ∧
    (initP pre post skip cap).CoinFree ∧ (initP pre post skip cap).pcount≤ThresholdPublicKeyPort.count pre post skip cap+2 := by
  obtain ⟨lf,cf⟩ := ThresholdPublicKeyPort.shape pre post skip cap
  have cnt := ThresholdPublicKeyPort.size pre post skip cap
  refine ⟨⟨trivial,lf,trivial⟩,?_,?_⟩
  · simpa only [initP,CoinFree,coinFreeB,Bool.true_and,Bool.and_true] using cf
  · simp [initP,pcount];omega

theorem init_run (pre post : Word) (skip cap : ℕ) (q st : Word) :
    (initP pre post skip cap).run (table q [] st)=table q [] (fresh (embedded pre post skip cap q)) := by
  simp only [initP,ThresholdPublicKeyPort.program,run_seq,run_prim,Prim.apply,run_dropL,
    NumberKit.run_emitW,run_appendP (by decide : (2:Fin 42)≠3)]
  funext i
  by_cases h2 : i=2 <;> by_cases h3 : i=3 <;>
    simp_all [table,Inline.layout,fresh,embedded,Function.update_apply,List.append_assoc]
  all_goals have ne : i.val≠2 := fun e => h2 (Fin.ext e)
  all_goals simp [ne]

theorem supported (params vk : Word) (l r : List Key) (cap : ℕ) (h : (MultiTapeTM.frame vk).length≤cap) :
    embedded (encodeTuple (l.map Prod.fst)) (encodeTuple (r.map Prod.fst)) (MultiTapeTM.frame params).length cap
      (encodeTuple [params,vk])=GenericThresholdSig.Adaptive.publicView l r vk := by
  simp [embedded,GenericThresholdSig.Adaptive.publicView,encodeTuple_append',encodeTuple_cons,encodeTuple_nil,
    List.take_of_length_le h,List.append_assoc]

theorem width (pre post : Word) (skip cap : ℕ) (q : Word) :
    (embedded pre post skip cap q).length ≤ pre.length+cap+post.length := by
  simp only [embedded,List.length_append];have := List.length_take_le cap (q.drop skip);omega

end Foundations.ThresholdSessionInit
