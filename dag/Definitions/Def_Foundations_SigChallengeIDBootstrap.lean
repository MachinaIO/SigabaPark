import Definitions.Def_Foundations_SigChallengeIDHostRun

/-! # Total initialization of the session store on arbitrary driver inputs -/
namespace Foundations.SigChallengeIDBootstrap
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDVerifierOpenPort (packet)
open MultiTapeTM (frame unframe dropFrame)

def key (weak : Bool) (q : W) := if weak then [] else unframe (dropFrame q)
def base := packet [] [] {}
def tailWord := base.drop 2
def setup (weak : Bool) (B : ℕ) : Prog 12 :=
  .prim (.clear 2) ⨾ (if weak then NumberKit.emitW 2 base else
    .prim (.copy 3 0) ⨾ rdN 4 3 9 (B+1) ⨾ .prim (.clear 4) ⨾ rdN 4 3 9 (B+1) ⨾
    .prim (.clear 3) ⨾ .prim (.snoc 2 false) ⨾ frmN 2 4 B ⨾ NumberKit.emitW 2 tailWord)

theorem width : ∀ q : W,(unframe q).length≤q.length
  | true :: _ :: xs => by simp only [unframe,List.length_cons];have := width xs;omega
  | [] | [true] | false :: _ => by simp [unframe]

theorem key_bound (weak : Bool) (q : W) : (key weak q).length≤q.length := by
  cases weak
  · exact (width _).trans (HashSignS.length_dropFrame_le _)
  · simp [key]

theorem canonical (params vk : W) : key false (encodeTuple [params,vk])=vk := by
  simp [key,encodeTuple_cons,encodeTuple_nil]

theorem law (weak : Bool) (B : ℕ) (q st : W) (hq : q.length≤B) :
    (setup weak B).run (outer q [] st)=outer q [] (packet (key weak q) [] {}) := by
  let src := Function.update (Function.update (outer q [] st) 2 []) 3 (Function.update (outer q [] st) 2 [] 0)
  have hd := (HashSignS.length_dropFrame_le q).trans hq
  have hk := (width (dropFrame q)).trans hd
  have layout (v : W) : packet v [] {}=false::(frame v++tailWord) := by
    simp [packet,SigChallengeIDJournalFrame.word,SigChallengeIDControlPorts.pack,tailWord,base,
      SigChallengeIDVerifierOpenPort.spent,SigChallengeIDVerifierJournal.journal,SigChallengeIDSlotOpening.bits,
      encodeTuple_nil,frame]
  cases weak
  · simp only [setup,Bool.false_eq_true,ite_false,key,run_seq,run_prim,Prim.apply]
    rw [HashSignS.run_rdN_gen (o:=4) (x:=3) (d:=9) (by decide) (by decide) (by decide) (B+1) src rfl
      (by change q.length<B+1;omega),HashSignS.run_rdN_gen (o:=4) (x:=3) (d:=9) (by decide) (by decide) (by decide) _ _ rfl
      (by change (dropFrame q).length<B+1;omega),
      run_frmN (o:=2) (a:=4) (by decide) _ _ (by exact hk),NumberKit.run_emitW,layout]
    funext i;fin_cases i <;> rfl
  · simp only [setup,ite_true,key,run_seq,run_prim,Prim.apply,NumberKit.run_emitW]
    funext i;fin_cases i <;> rfl

theorem resources (weak : Bool) (B : ℕ) : (setup weak B).LoopFree ∧ (setup weak B).CoinFree ∧
    (setup weak B).pcount≤40*(B+2) := by
  have a := cf_rdN (4:Fin 12) 3 9 (B+1)
  have b := cf_frmN (2:Fin 12) 4 B
  have c := NumberKit.coinFree_emitW (2:Fin 12) base
  have d := NumberKit.coinFree_emitW (2:Fin 12) tailWord
  have l : base.length=8 := rfl
  have m : tailWord.length=6 := rfl
  cases weak <;> simp [setup,LoopFree,lf_rdN,lf_frmN,DHM.lf_emitW,CoinFree,coinFreeB,pcount,
    pcount_rdN,pcount_frmN,DHM.pcount_emitW,l,m] at * <;> simp_all <;> omega

end Foundations.SigChallengeIDBootstrap
