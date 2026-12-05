import Definitions.Def_Foundations_ThresholdSetupGame

/-! # Installing the ordinary public key in the threshold public vector -/
namespace Foundations.ThresholdPublicKeyPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MRoutine Cslib GlueP ElGamalM GGMHM
open GenericThresholdSig (Word Key)
open ThresholdSetupPacket (table fresh)

def program (before after : Word) (skip B : ℕ) : Prog 42 :=
  .prim (.copy 3 0) ⨾ dropL 3 skip ⨾ NumberKit.emitW 2 (true::before) ⨾ appendP 2 3 B ⨾
    NumberKit.emitW 2 after

theorem shape (a b : Word) (skip B : ℕ) :
    (program a b skip B).LoopFree ∧ (program a b skip B).CoinFree := by
  have d := cf_dropL (3:Fin 42) skip
  have u := NumberKit.coinFree_emitW (2:Fin 42) (true::a)
  have v := NumberKit.coinFree_emitW (2:Fin 42) b
  have ap := coinFree_appendP (2:Fin 42) 3 B
  refine ⟨⟨trivial,lf_dropL ..,DHM.lf_emitW ..,loopFree_appendP ..,DHM.lf_emitW ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [program,coinFreeB, *]

theorem program_run (params vk : Word) (pre post : List Key) (B : ℕ) (h : (MultiTapeTM.frame vk).length≤B) :
    let q := encodeTuple [params,vk]
    run (program (encodeTuple (pre.map Prod.fst)) (encodeTuple (post.map Prod.fst)) (MultiTapeTM.frame params).length B)
      (table q [] []) = table q [] (fresh (GenericThresholdSig.Adaptive.publicView pre post vk)) := by
  intro q
  have suf : q.drop (MultiTapeTM.frame params).length = MultiTapeTM.frame vk := by
    simp [q,encodeTuple_cons,encodeTuple_nil]
  simp only [program,run_seq,run_prim,Prim.apply,run_dropL,NumberKit.run_emitW,run_appendP (by decide : (2:Fin 42)≠3)]
  funext i
  by_cases h2 : i=2 <;> by_cases h3 : i=3 <;>
    simp_all [table,Inline.layout,fresh,GenericThresholdSig.Adaptive.publicView,encodeTuple_append',
      encodeTuple_cons,List.take_of_length_le h,List.drop_eq_nil_of_le h,Function.update_apply,List.append_assoc]
  all_goals have ne : i.val ≠ 2 := fun e => h2 (Fin.ext e)
  all_goals simp [ne]

def count (a b : Word) (skip B : ℕ) := a.length+b.length+skip+2*B+8

theorem size (a b : Word) (skip B : ℕ) : (program a b skip B).pcount≤count a b skip B := by
  simp [program,pcount,count,pcount_dropL,DHM.pcount_emitW,pcount_appendP]
  omega

noncomputable def routine (ops : ℕ) (a b : Word) (skip B V : ℕ) :=
  fwdF (liftOps (ops':=ops) (XProg.prog (program a b skip B)).compile) (RejectionForward.work (count a b skip B) V)

theorem resources (ops : ℕ) (a b : Word) (skip B V : ℕ) :
    (routine ops a b skip B V).time=RejectionForward.work (count a b skip B) V ∧
      Fintype.card (routine ops a b skip B V).State≤60*count a b skip B := by
  refine ⟨rfl,?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (shape a b skip B).1).trans (Nat.mul_le_mul_left _ (size a b skip B))

theorem runs {ops : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word) (params vk : Word)
    (pre post : List Key) (B V : ℕ) (h : (MultiTapeTM.frame vk).length≤B)
    (hv : (encodeTuple [params,vk]).length≤V) :
    let q := encodeTuple [params,vk]
    let a := encodeTuple (pre.map Prod.fst)
    let b := encodeTuple (post.map Prod.fst)
    Relay.FwdRuns O (routine ops a b (MultiTapeTM.frame params).length B V) (table q [] [])
      (fun u => PMF.pure (table q [] (fresh (GenericThresholdSig.Adaptive.publicView pre post vk)),u)) := by
  intro q a b
  let skip := (MultiTapeTM.frame params).length
  let P := program a b skip B
  let s := table q [] []
  have fit : Fits s (fun _ => V) := by intro i;simp only [s,table,Inline.layout];split_ifs <;> simp_all [q]
  obtain ⟨lf,cf⟩ := shape a b skip B
  have ht := timeBoundT_le_pcount P lf (fun _ => V) (fun _ => le_refl V)
  have cnt : P.pcount≤count a b skip B := size a b skip B
  have clock : P.timeBoundT (fun _ => V) ≤ RejectionForward.work (count a b skip B) V := by
    apply ht.trans (Nat.mul_le_mul cnt _);omega
  have localRun := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ lf) (fun _ => V))
  have cert := localRun.mono (show (XProg.prog P).timeBoundT (fun _ => V) ≤ _ from clock)
    (P':=fun v => v=s) (fun _ e => e ▸ fit)
  have den : P.denote s = pure (table q [] (fresh (GenericThresholdSig.Adaptive.publicView pre post vk))) := by
    rw [denote_eq_run_of_coinFree P cf]
    exact congrArg pure (program_run params vk pre post B h)
  have exactRun := fwdRuns_of_sruns O _ _ cert s rfl
  simpa only [routine,ProbOracleComp.runWith_sample,XProg.denote,den,ProbComp.eval_pure,PMF.pure_map] using exactRun

end Foundations.ThresholdPublicKeyPort
