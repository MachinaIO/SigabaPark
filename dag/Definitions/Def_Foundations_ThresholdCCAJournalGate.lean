import Definitions.Def_Foundations_ThresholdCCAAdmission
import Definitions.Def_Foundations_ThresholdCCAOpenWidth

/-! # Shared-layout capacity and associated-data checks on the private session journal -/
namespace Foundations.ThresholdCCAJournalGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP EtMR ElGamalM
open GenericThresholdSig (Word)
open ThresholdCCAIngress (live)
open ThresholdCCAReplay (history entry)
open GenericThresholdDecC.Hybrid (ChallengeLog)

def emb (i : Fin 6) : Fin 42 := ⟨20+i.val,by omega⟩
private theorem inj : Function.Injective emb := by decide
private theorem mapping (P : Prog 6) : ((P.map emb).LoopFree ↔ P.LoopFree) ∧
    (P.map emb).coinFreeB=P.coinFreeB ∧ (P.map emb).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,LoopFree,coinFreeB,pcount]

def inner (enc : Bool) (W K : ℕ) : Prog 6 :=
  if enc then RejectionAdmission.room W K else
    PKE.HybridRelay.scan W K ⨾ .ifBit 4 (.prim (.clear 4)) (putW 4 [true])

theorem inspect (enc : Bool) (W K : ℕ) (cs : List Word) (w : Word) (s : Store 42)
    (h23 : s 23=encodeTuple cs) (h22 : s 22=encodeTuple cs) (h21 : s 21=w)
    (h25 : s 25=[]) (hk : cs.length≤K) (hw : ∀ x∈cs,x.length<W) :
    ((inner enc W K).map emb).run s 24 =
      if (if enc then decide (cs.length<K) else decide (w∉cs)) then [true] else [] := by
  change ((inner enc W K).map emb).run s (emb 4)=_
  rw [run_map inj,Function.Injective.extend_apply inj]
  let v := s ∘ emb
  have a : v 3=encodeTuple cs := h23
  have b : v 2=encodeTuple cs := h22
  have c : v 1=w := h21
  have d : v 5=[] := h25
  change (inner enc W K).run v 4=_
  cases enc with
  | true => simpa [inner] using RejectionAdmission.room_result W K cs v a d hw
  | false =>
    have hit := PKE.HybridRelay.scan_result W K cs v hk hw b d
    rw [c] at hit
    by_cases e : w∈cs <;> simp [inner,run_seq,run_ifBit,hit,e,hd,run_prim,Prim.apply,run_putW]

private theorem outside (P : Prog 6) (s : Store 42) : (P.map emb).run s 2=s 2 := by
  rw [run_map inj,Function.extend_apply']
  rintro ⟨i,hi⟩
  have h := congrArg Fin.val hi
  change 20+i.val=2 at h
  omega

def journal (log : ChallengeLog) := log.map (fun x => GGM.encE (entry x.2))

theorem records (log : ChallengeLog) : history log=encodeTuple (journal log) := by
  simp [history,ThresholdCCAReplay.table,Cascade.RedLookup.tableWord,journal,List.map_map,Function.comp_def]

theorem contains (log : ChallengeLog) (d : Word) : GGM.encE (entry d)∈journal log ↔ d∈log.map Prod.snd := by
  simp only [journal,List.mem_map]
  constructor
  · rintro ⟨z,hz,eqn⟩
    have e := encodeTuple_injective eqn
    exact ⟨z,hz,List.cons.inj e |>.1⟩
  · rintro ⟨z,hz,rfl⟩;exact ⟨z,hz,rfl⟩

def load (enc : Bool) (B : ℕ) : Prog 42 :=
  if enc then Prog.nop 0 else rdL 12 39 (B+1) [16,17] ⨾ putW 18 [true] ⨾ frmL 21 (B+1) [17,18,19]

def work (enc : Bool) (B K : ℕ) : Prog 42 :=
  .prim (.copy 12 39) ⨾ .prim (.clear 39) ⨾ .prim (.copy 13 2) ⨾ .prim (.tail 13) ⨾
  rdL 13 39 (B+1) [14,15] ⨾ .prim (.copy 22 13) ⨾ .prim (.copy 23 13) ⨾
  load enc B ⨾ (inner enc (2*B+7) K).map emb

def scrub := (List.finRange 42).filter fun i => decide (i≠2 ∧ i≠30)
def gate (enc : Bool) (B K : ℕ) := work enc B K ⨾ .prim (.copy 30 24) ⨾ clrs scrub

theorem marker (enc : Bool) (B K : ℕ) (pk L q c d : Word) (log : ChallengeLog)
    (hpk : pk.length≤B) (hL : L.length≤B) (hq : enc=false → q=encodeTuple [c,d])
    (hc : c.length≤B) (hd : d.length≤B) (hk : log.length≤K) (hw : ∀ z∈log,z.2.length≤B) :
    let st := live pk L (history log)
    (work enc B K).run (Function.update (lv [] st) 39 q) 24 =
      (if (if enc then decide (log.length<K) else decide (d∉log.map Prod.snd)) then [true] else []) ∧
      (work enc B K).run (Function.update (lv [] st) 39 q) 2=st := by
  intro st
  let cs := journal log
  have fit : ∀ x∈cs,x.length<2*B+7 := by
    intro x hx;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have h := hw z hz
    simp [GGM.encE,entry,GGM.length_encodeTuple'];omega
  have len : cs.length=log.length := by simp [cs,journal]
  have he := records log
  simp only [work,run_seq,run_prim,Prim.apply]
  rw [run_rdL (x:=13) (d:=39) (by decide) (B+1) [14,15] [pk,L] (history log) _ rfl (by decide) (by decide)
    (by intro w h;simp at h;rcases h with rfl|rfl <;> omega) (by simp [st,live,lv]) (by simp)]
  cases enc with
  | true =>
    simp only [load,ite_true,run_nop]
    rw [inspect true _ _ cs ([] : Word) _ (by simpa using he) (by simpa using he)
      (by simp [updApp,lv]) (by simp [updApp,lv]) (len ▸ hk) fit,len,outside]
    simp [lv,updApp]
  | false =>
    obtain rfl := hq rfl
    simp only [load,Bool.false_eq_true,ite_false,run_seq,run_putW]
    rw [run_rdL (x:=12) (d:=39) (by decide) (B+1) [16,17] [c,d] [] _ rfl (by decide) (by decide)
      (by intro w h;simp at h;rcases h with rfl|rfl <;> omega) (by simp [updApp,lv]) (by simp [updApp,lv]),
      run_frmL_full 21 (B+1) [17,18,19] _ (by decide) (by decide) (by
        intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [updApp,lv] <;> omega)]
    rw [inspect false _ _ cs (GGM.encE (entry d)) _ (by simpa [clrL,updApp,lv] using he)
      (by simpa [clrL,updApp,lv] using he) (by simp [GGM.encE,entry,updApp,lv])
      (by simp [clrL,updApp,lv]) (len ▸ hk) fit,outside]
    by_cases h : d∈log.map Prod.snd <;> simp [cs,contains log d,h,clrL,updApp,lv]

theorem law (enc : Bool) (B K : ℕ) (pk L q c d : Word) (log : ChallengeLog)
    (hpk : pk.length≤B) (hL : L.length≤B) (hq : enc=false → q=encodeTuple [c,d])
    (hc : c.length≤B) (hd : d.length≤B) (hk : log.length≤K) (hw : ∀ z∈log,z.2.length≤B) :
    let st := live pk L (history log)
    (gate enc B K).run (Function.update (lv [] st) 39 q) =
      Function.update (lv [] st) 30 (if (if enc then decide (log.length<K) else decide (d∉log.map Prod.snd)) then [true] else []) := by
  intro st
  obtain ⟨flag,state⟩ := marker enc B K pk L q c d log hpk hL hq hc hd hk hw
  funext i
  simp only [gate,run_seq,run_prim,Prim.apply,run_clrs]
  by_cases a : i=2
  · subst i;simpa [scrub,lv,st] using state
  by_cases b : i=30
  · subst i;simpa [scrub,st] using flag
  · simp [scrub,a,b,lv,Function.update_apply]

theorem bounds (enc : Bool) (B K : ℕ) :
    (gate enc B K).LoopFree ∧ (gate enc B K).CoinFree ∧
      (gate enc B K).pcount≤1000*(B+1)+K*(8*(2*B+7)+8) := by
  let W := 2*B+7
  have roomL := RejectionAdmission.room_lf W K
  have roomC := RejectionAdmission.room_cf W K
  have scanL := PKE.HybridRelay.scan_lf W K
  have scanC := PKE.HybridRelay.scan_coinFree W K
  have f := coinFree_putW (4:Fin 6) [true]
  have g := loopFree_putW (4:Fin 6) [true]
  have M := mapping (inner enc W K)
  have il : (inner enc W K).LoopFree := by cases enc <;> simp [inner,roomL,scanL,LoopFree,g]
  have ic : (inner enc W K).CoinFree := by
    simp only [CoinFree] at *
    cases enc <;> simp [inner,coinFreeB,roomC,scanC,f]
  have size : (inner enc W K).pcount≤K*(8*W+8)+6 := by
    have room := RejectionCPA.room_count K W
    cases enc <;> simp [inner,pcount,pcount_putW,RejectionCPA.room_count,PKE.HybridRelay.scan_count] <;> nlinarith
  have a := cf_rdL (13:Fin 42) 39 (B+1) [14,15]
  have b := cf_rdL (12:Fin 42) 39 (B+1) [16,17]
  have c := coinFree_putW (18:Fin 42) [true]
  have d := cf_frmL (21:Fin 42) (B+1) [17,18,19]
  have ll : (load enc B).LoopFree := by cases enc <;> simp [load,LoopFree,Prog.nop,lf_rdL,lf_frmL,loopFree_putW]
  have lc : (load enc B).CoinFree := by
    simp only [CoinFree] at *
    cases enc <;> simp [load,coinFreeB,Prog.nop,b,c,d]
  have cnt : (load enc B).pcount≤100*(B+1) := by
    cases enc <;> simp [load,pcount,pcount_rdL,pcount_frmL,pcount_putW,Prog.nop] <;> omega
  have sc : scrub.length≤42 := (List.length_filter_le ..).trans_eq (List.length_finRange ..)
  have il' := M.1.mpr il
  have ic' := M.2.1.trans ic
  have sz := M.2.2.le.trans size
  change ((inner enc (2*B+7) K).map emb).pcount≤_ at sz
  constructor
  · simpa [gate,work,LoopFree,lf_rdL,lf_clrs,ll,W] using il'
  constructor
  · have cl := cf_clrs scrub
    simp only [CoinFree] at *
    simpa [gate,work,coinFreeB,a,lc,cl,W] using ic'
  · simp only [gate,work,pcount,pcount_rdL,pcount_clrs,List.length_cons,List.length_nil]
    dsimp only [W] at sz
    omega

end Foundations.ThresholdCCAJournalGate
