import Definitions.Def_Foundations_SealedTagRecordSampler

/-! Read the private newest-first history from the runtime word. Each match
overwrites the previous match so duplicate IVs return the oldest row. -/
set_option maxRecDepth 4096
namespace Foundations.SealedTagHistorySearch
open Cslib Turing SigabaNeo Tape Tape.Prog ElGamalM GlueP GGMHM SealedTagOneSignature
open SealedTagRecordTape (privateWord)
def packed (rs : History) := encodeTuple (rs.map privateWord)
def suffix (r : Row) := match r.kept with
  | none => encodeTuple [r.payload]
  | some ((m,t),p) => encodeTuple [r.payload,m,t,p]
theorem head (r : Row) : privateWord r=MultiTapeTM.frame r.iv ++ suffix r := by
  cases r with | mk iv u kept => cases kept <;> rfl
def read (o x : Fin 42) (B : ℕ) := .prim (.clear o) ⨾ .prim (.clear 40) ⨾ rdN o x 40 (B+1)
theorem take (o x : Fin 42) (ox : o≠x) (od : o≠40) (xd : x≠40)
    (B : ℕ) (w tail : W) (s : Store 42) (h : s x=MultiTapeTM.frame w++tail) (hb : w.length≤B) :
    (read o x B).run s=Function.update (Function.update (Function.update s 40 []) o w) x tail := by
  simp only [read,run_seq,run_prim,Prim.apply]
  rw [run_rdN ox od xd w tail _ _ (by simp [xd,ox.symm,h]) (by simp) (by omega)]
  simp only [Function.update_of_ne od,Function.update_self,List.nil_append]
  rw [Function.update_comm (Ne.symm od),Function.update_idem]
  rw [Function.update_comm od]
def step (B : ℕ) : Prog 42 :=
  read 4 3 B ⨾ .prim (.copy 5 4) ⨾ read 6 5 B ⨾ .prim (.eq 1 6 7) ⨾
    .ifBit 7 (.prim (.copy 41 4)) (Prog.nop 41)
def scan (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | j+1 => .ifBlank 3 (Prog.nop 41) (step B ⨾ scan B j)
def answer (iv : W) (rs : History) (prev : W) :=
  ((rs.reverse.find? (fun r => r.iv==iv)).map privateWord).getD prev
theorem cons_answer (iv : W) (r : Row) (rs : History) (prev : W) :
    answer iv (r::rs) prev=answer iv rs (if iv=r.iv then privateWord r else prev) := by
  simp only [answer,List.reverse_cons,List.find?_append]
  cases rs.reverse.find? (fun r => r.iv==iv) with
  | none => by_cases h : iv=r.iv
            · subst iv; simp
            · simp [h,Ne.symm h]
  | some x => rfl
theorem correct (B j : ℕ) (rs : History) (iv : W) (s : Store 42)
    (len : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B)
    (key : s 1=iv) (input : s 3=packed rs) :
    (scan B j).run s 41=answer iv rs (s 41) := by
  induction j generalizing rs s with
  | zero => obtain rfl : rs=[] := List.length_eq_zero_iff.mp (by omega);simp [scan,answer,run_nop]
  | succ j ih =>
    cases rs with
    | nil => change s 3=[] at input; simp [scan,run_ifBlank,input,run_nop,answer]
    | cons r rs =>
      have inp : s 3=MultiTapeTM.frame (privateWord r) ++ packed rs := input
      have lim := fit r (by simp)
      have kiv : r.iv.length≤B := by rw [head,List.length_append,length_frame] at lim;omega
      have nonempty : s 3≠[] := by rw [inp];cases hh : privateWord r <;> simp [MultiTapeTM.frame]
      let z := (step B).run s
      have first := take 4 3 (by decide) (by decide) (by decide) B (privateWord r) (packed rs) s inp lim
      let tmp := (Prim.copy (5:Fin 42) 4).apply ((read 4 3 B).run s)
      have second := take 6 5 (by decide) (by decide) (by decide) B r.iv (suffix r) tmp
        (by simp [tmp,Prim.apply,first,head]) kiv
      have shape : z 1=iv ∧ z 3=packed rs ∧ z 41=(if iv=r.iv then privateWord r else s 41) := by
        dsimp only [z,step]
        simp only [run_seq,run_prim,show (Prim.copy (5:Fin 42) 4).apply ((read 4 3 B).run s)=tmp from rfl,second,run_ifBit]
        by_cases e : iv=r.iv <;> simp [Prim.apply,tmp,first,key,e,hd,run_nop,run_prim]
      rw [scan,run_ifBlank,if_neg nonempty,run_seq,cons_answer]
      exact (ih rs z (by simpa using len) (fun a h => fit a (by simp [h])) shape.1 shape.2.1).trans (congrArg _ shape.2.2)
theorem shape (B j : ℕ) : (scan B j).LoopFree ∧ (scan B j).CoinFree := by
  have lf (o x : Fin 42) : (read o x B).LoopFree := ⟨trivial,trivial,lf_rdN ..⟩
  have cf (o x : Fin 42) : (read o x B).CoinFree := by simpa [read,CoinFree,coinFreeB] using cf_rdN o x 40 (B+1)
  have a : (step B).LoopFree := ⟨lf ..,trivial,lf ..,trivial,trivial,trivial⟩
  have b : (step B).CoinFree := by simp [step,CoinFree,coinFreeB,Prog.nop,show (read 4 3 B).coinFreeB=true from cf ..,show (read 6 5 B).coinFreeB=true from cf ..]
  induction j with
  | zero => exact ⟨trivial,rfl⟩
  | succ j ih => exact ⟨⟨trivial,a,ih.1⟩,by simpa [scan,CoinFree,coinFreeB,Prog.nop] using And.intro b ih.2⟩
theorem count (B j : ℕ) : (scan B j).pcount≤1+j*(32*(B+1)+32) := by
  induction j with
  | zero => simp [scan,Prog.nop,pcount]
  | succ j ih =>
    simp only [scan,step,read,pcount,Prog.nop,pcount_rdN,Nat.succ_mul] at *;omega
def capacity (B j : ℕ) := B+j*(2*B+1)+1
theorem room (B j : ℕ) (rs : History) (len : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) :
    (packed rs).length≤j*(2*B+1) := by
  induction rs generalizing j with
  | nil => simp [packed,encodeTuple_nil]
  | cons r rs ih =>
    cases j with
    | zero => simp at len
    | succ j =>
      have bound := ih j (by simpa using len) (fun r h => fit r (List.mem_cons_of_mem _ h))
      have top := fit r (List.mem_cons_self ..)
      change (MultiTapeTM.frame (privateWord r) ++ packed rs).length≤_
      rw [List.length_append,length_frame,Nat.succ_mul j (2*B+1)];omega
noncomputable def machine (B j : ℕ) :=
  parseM [1,3] (scan B j) (capacity B j+1) (4*capacity B j+2)
theorem search (B j : ℕ) (rs : History) (iv : W) (key : iv.length≤B) (len : rs.length≤j)
    (fit : ∀ r∈rs,(privateWord r).length≤B) :
    (machine B j).run (encodeTuple [iv,packed rs])=PMF.pure (answer iv rs []) := by
  have sz := room B j rs len fit
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w h;simp at h;rcases h with rfl|rfl <;> unfold capacity <;> omega)
    (by simp [GGM.length_encodeTuple',capacity];omega)]
  apply congrArg PMF.pure
  exact correct B j rs iv _ len fit (by simp [ld,updApp]) (by simp [ld,updApp])
theorem resource : ∃ K : ℕ, K=GGMHM.KM*256^2 ∧ ∀ B j,(machine B j).cost≤K*(B+1)^2*(j+1)^2 := by
  refine ⟨_,rfl,?_⟩
  intro B j
  have b := count B j
  have lim : 4*capacity B j+2+[1,3].length*(8*(capacity B j+1)+2)+(scan B j).pcount+2≤256*(B+1)*(j+1) := by
    simp only [List.length_cons,List.length_nil] 
    unfold capacity; nlinarith
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 2)).trans_eq (by ring)
end Foundations.SealedTagHistorySearch
