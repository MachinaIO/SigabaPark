import Definitions.Def_Foundations_ThresholdCCAJournalGate

/-! # Active-session routing and correspondence with the adaptive game parser -/
namespace Foundations.ThresholdCCARequestGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM EtMR
open GenericThresholdSig (Word)
open ThresholdCCAAdmission (admitted shapes grammar lengths)

def emb (i : Fin 6) : Fin 42 := if i=0 then 39 else if i=4 then 30 else ⟨15+i.val,by omega⟩
private theorem inj : Function.Injective emb := by decide
def scan (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) := (NonceRouteGrammar.scan (shapes p enc T)).map emb
def gate (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) : Prog 42 :=
  .ifBlank 2 (.prim (.clear 39)) (.ifBit 2 (.prim (.clear 39)) (scan p enc T ⨾ clrs ThresholdCCAJournalGate.scrub))
def active (st : Word) := match st with | false::_ => true | _ => false

theorem law (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) (q st : Word) :
    (gate p enc T).run (Function.update (lv [] st) 39 q) =
      Function.update (lv [] st) 30 (if active st && admitted p enc T q then [true] else []) := by
  let s := Function.update (lv [] st) 39 q
  let P := NonceRouteGrammar.scan (shapes p enc T)
  have flag : (P.map emb).run s 30 = if admitted p enc T q then [true] else [] := by
    change (P.map emb).run s (emb 4)=_
    rw [run_map inj,Function.Injective.extend_apply inj,NonceRouteGrammar.scan_run]
    simp [admitted,s,Function.comp_def,emb]
  have state : (P.map emb).run s 2=s 2 := by
    rw [run_map inj,Function.extend_apply']
    rintro ⟨i,h⟩;fin_cases i <;> contradiction
  have blank : Function.update (Function.update (lv [] st) 39 q) 39 []=Function.update (lv [] st) 30 [] := by
    funext i;by_cases a : i=39 <;> by_cases b : i=30 <;> simp_all [lv,Function.update_apply]
  cases st with
  | nil => simp [gate,run_ifBlank,active,lv,run_prim,Prim.apply] at blank ⊢;exact blank
  | cons b st =>
    cases b with
    | true => simpa [gate,run_ifBlank,run_ifBit,hd,active,lv,run_prim,Prim.apply] using blank
    | false =>
      simp only [gate,run_ifBlank,run_ifBit]
      rw [if_neg (by simp [lv]),if_neg (by simp [lv,hd]),run_seq]
      funext i
      rw [run_clrs]
      by_cases a : i=2
      · subst i;simpa [s,P,scan,ThresholdCCAJournalGate.scrub,lv] using state
      by_cases b : i=30
      · subst i;simpa [s,P,scan,ThresholdCCAJournalGate.scrub,active] using flag
      · simp [ThresholdCCAJournalGate.scrub,a,b,lv]

private theorem mapping (P : Prog 6) : ((P.map emb).LoopFree ↔ P.LoopFree) ∧
    (P.map emb).coinFreeB=P.coinFreeB ∧ (P.map emb).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,LoopFree,coinFreeB,pcount]

theorem bounds (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) :
    (gate p enc T).LoopFree ∧ (gate p enc T).CoinFree ∧
    (gate p enc T).pcount≤(T+1)^2*(36*T+27)+55 := by
  let P := NonceRouteGrammar.scan (shapes p enc T)
  have lf := (mapping P).1.mpr (NonceRouteGrammar.scan_lf _)
  have cf := (mapping P).2.1.trans (NonceRouteGrammar.scan_cf _)
  have size := (mapping P).2.2.le.trans (NonceRouteGrammar.scan_count _)
  have w := ThresholdCCAAdmission.weight_bound p enc T
  have cl := cf_clrs ThresholdCCAJournalGate.scrub
  have sc : ThresholdCCAJournalGate.scrub.length≤42 := (List.length_filter_le ..).trans_eq (List.length_finRange ..)
  refine ⟨⟨trivial,trivial,lf,lf_clrs _⟩,?_,?_⟩
  · simp only [CoinFree] at *
    simp [gate,scan,coinFreeB,cl,show ((NonceRouteGrammar.scan (shapes p enc T)).map emb).coinFreeB=true from cf]
  · simp only [gate,scan,pcount,pcount_clrs];dsimp only [P] at size;omega

theorem encryption (p : ThresholdDec.Params) (T : ℕ) (q : Word) (h : q.length≤T) :
    admitted p true T q=true ↔ ∃ a b d : Word,decodeArgs 3 q=some [a,b,d] ∧
      ThresholdDec.IsMsg p a ∧ ThresholdDec.IsMsg p b ∧ a.length=b.length ∧ ThresholdDec.IsAD p d := by
  rw [grammar]
  constructor
  · rintro ⟨n,_,msg,k,_,tag,xs,hx,rfl⟩
    cases xs with
    | nil => simp [lengths] at hx
    | cons a xs =>
      cases xs with
      | nil => simp [lengths] at hx
      | cons b xs =>
        cases xs with
        | nil => simp [lengths] at hx
        | cons d xs =>
          simp [lengths] at hx
          obtain ⟨ha,hb,hd,rfl⟩ := hx
          exact ⟨a,b,d,CPACipher.decodeArgs_encodeTuple [a,b,d],by simpa [ThresholdDec.IsMsg,HasLen,ha] using msg rfl,by simpa [ThresholdDec.IsMsg,HasLen,hb] using msg rfl,ha.trans hb.symm,by simpa [ThresholdDec.IsAD,HasLen,hd] using tag⟩
  · rintro ⟨a,b,d,dec,ma,mb,e,ad⟩
    obtain rfl := StreamCipher.Handler.decodeArgs_eq_some dec
    simp [GGM.length_encodeTuple'] at h
    exact ⟨a.length,by omega,fun _ => ma,d.length,by omega,ad,[a,b,d],by simp [lengths,e],rfl⟩

theorem opening (p : ThresholdDec.Params) (T : ℕ) (q : Word) (h : q.length≤T) :
    admitted p false T q=true ↔ ∃ c d : Word,decodeArgs 2 q=some [c,d] ∧ ThresholdDec.IsAD p d := by
  rw [grammar]
  constructor
  · rintro ⟨n,_,_,k,_,tag,xs,hx,rfl⟩
    cases xs with
    | nil => simp [lengths] at hx
    | cons c xs =>
      cases xs with
      | nil => simp [lengths] at hx
      | cons d xs =>
        simp [lengths] at hx
        obtain ⟨_,hd,rfl⟩ := hx
        exact ⟨c,d,CPACipher.decodeArgs_encodeTuple [c,d],by simpa [ThresholdDec.IsAD,HasLen,hd] using tag⟩
  · rintro ⟨c,d,dec,ad⟩
    obtain rfl := StreamCipher.Handler.decodeArgs_eq_some dec
    simp [GGM.length_encodeTuple'] at h
    exact ⟨c.length,by omega,by simp,d.length,by omega,ad,[c,d],by simp [lengths],rfl⟩

end Foundations.ThresholdCCARequestGate
