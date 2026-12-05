import Definitions.Def_Foundations_ThresholdCCAJournalGate

/-! # Routing valid and malformed opening vectors on the live session tapes -/
namespace Foundations.ThresholdCCAVectorGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM EtMR
open GenericThresholdSig (Word)
open GenericThresholdSig.ShareTape (parts state)

def code (T n b : ℕ) : Prog 42 :=
  .prim (.copy 12 39) ⨾ .prim (.clear 39) ⨾ rdN 13 12 39 (T+1) ⨾ .prim (.copy 30 13) ⨾
    GenericThresholdSig.ShareTape.code T b n ⨾ .prim (.eq 13 33 24) ⨾
    .ifBit 24 (putW 30 [true]) (.prim (.clear 30)) ⨾ clrs ThresholdCCAJournalGate.scrub

theorem comparison (n b : ℕ) (c : Word) :
    GenericThresholdDecC.VectorGuard.check n b c=true ↔ c=encodeTuple (parts b n c) := by
  constructor
  · intro h;exact (of_decide_eq_true h).2
  · intro h
    exact (GenericThresholdDecC.VectorGuard.accepts ..).2 ⟨_,GenericThresholdSig.ShareTape.parts_len ..,
      GenericThresholdSig.ShareTape.parts_width b n c,h.symm⟩

theorem law (T n b : ℕ) (st c d : Word) (hc : c.length≤T) :
    (code T n b).run (Function.update (lv [] st) 39 (encodeTuple [c,d])) =
      Function.update (lv [] st) 30 (if GenericThresholdDecC.VectorGuard.check n b c then [true] else []) := by
  let s := lv [] st
  let u : Store 42 := Function.update (Function.update (Function.update (Function.update s 39 (encodeTuple [c,d])) 12
    (encodeTuple [c,d])) 39 []) 13 c
  let v := Function.update u 12 (encodeTuple [d])
  have init : Function.update v 30 (v 13)=state v c [] := by
    funext i;by_cases h : i=30 <;> by_cases g : i=33 <;> simp_all [s,v,u,state,lv,Function.update_apply]
  have doneVec := GenericThresholdSig.ShareTape.code_run T b n v c [] hc
    (by simp [s,v,u,lv]) (by simp [s,v,u,lv]) (by simp [s,v,u])
  simp only [code,run_seq,run_prim,Prim.apply]
  rw [run_rdN (by decide : (13:Fin 42)≠12) (by decide) (by decide) c (encodeTuple [d]) (T+1) _
    (by simp [encodeTuple_cons]) (by simp) (by omega)]
  change (clrs _).run ((Prog.ifBit 24 (putW 30 [true]) (.prim (.clear 30))).run
    ((Prim.eq 13 33 24).apply ((GenericThresholdSig.ShareTape.code T b n).run (Function.update v 30 (v 13)))))=_
  rw [init,doneVec,run_ifBit]
  by_cases ok : c=encodeTuple (parts b n c)
  · have chk := (comparison n b c).2 ok
    simp [Prim.apply,state,v,u,s,hd,eq_true ok,chk,lv,run_putW]
    funext i
    by_cases h : i=2 <;> by_cases g : i=30 <;> simp [h,g,run_clrs,ThresholdCCAJournalGate.scrub,lv,Function.update_apply]
  · have chk : GenericThresholdDecC.VectorGuard.check n b c=false := by
      apply Bool.eq_false_iff.mpr;exact fun h => ok ((comparison n b c).1 h)
    simp [Prim.apply,state,v,u,s,hd,ok,chk,lv,run_prim]
    funext i
    by_cases h : i=2 <;> by_cases g : i=30 <;> simp [h,g,run_clrs,ThresholdCCAJournalGate.scrub,lv,Function.update_apply]

theorem bounds (T n b : ℕ) :
    (code T n b).LoopFree ∧ (code T n b).CoinFree ∧ (code T n b).pcount≤100*(T+1)+n*(20*(T+b+1)) := by
  obtain ⟨lf,cf⟩ := GenericThresholdSig.ShareTape.shape T b n
  have a := cf_rdN (13:Fin 42) 12 39 (T+1)
  have d := coinFree_putW (30:Fin 42) [true]
  have f := cf_clrs ThresholdCCAJournalGate.scrub
  constructor
  · simp [code,LoopFree,lf,lf_rdN,loopFree_putW,lf_clrs]
  constructor
  · simp only [CoinFree] at *
    simp [code,coinFreeB,cf,a,d,f]
  · have sz := GenericThresholdSig.ShareTape.count_code T b n
    have sc : ThresholdCCAJournalGate.scrub.length≤42 := (List.length_filter_le ..).trans_eq (List.length_finRange ..)
    simp [code,pcount,pcount_rdN,pcount_putW,pcount_clrs];omega

end Foundations.ThresholdCCAVectorGate
