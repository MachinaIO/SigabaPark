import Definitions.Def_Foundations_ThresholdCCARequest

/-! # Building nested threshold packets while keeping the sampled fields available -/
namespace Foundations.ThresholdPacketWiring
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)
abbrev Reg := Fin 42

def frames (B : ℕ) (dst : Reg) : List Reg → Prog 42
  | [] => Prog.nop dst
  | i::is => .prim (.copy 38 i) ⨾ frmN dst 38 B ⨾ frames B dst is

theorem frames_shape (B : ℕ) (dst : Reg) (is : List Reg) :
    (frames B dst is).LoopFree ∧ (frames B dst is).CoinFree ∧
    (frames B dst is).pcount=is.length*(5*B+3)+1 := by
  induction is with
  | nil => simp [frames,Prog.nop,LoopFree,CoinFree,coinFreeB,pcount]
  | cons i is ih =>
    have cf := cf_frmN dst (38:Reg) B
    refine ⟨⟨trivial,lf_frmN ..,ih.1⟩,?_,?_⟩
    · simpa only [frames,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true] using And.intro cf ih.2.1
    · simp [frames,pcount,pcount_frmN,ih.2.2,Nat.add_mul];omega

theorem frames_run (B : ℕ) (dst : Reg) (is : List Reg) (s : Store 42) (distinct : dst≠38)
    (clean : s 38=[]) (safe : ∀ i ∈ is,i≠dst ∧ i≠38) (fit : ∀ i ∈ is,(s i).length≤B) :
    (frames B dst is).run s=Function.update s dst (s dst++encodeTuple (is.map s)) := by
  induction is generalizing s with
  | nil => simp [frames,run_nop,encodeTuple_nil,Function.update_eq_self]
  | cons i is ih =>
    simp only [frames,run_seq,run_prim,Prim.apply]
    rw [run_frmN distinct B _ (by simpa using fit i (by simp))]
    let next := Function.update s dst (s dst++MultiTapeTM.frame (s i))
    have same : Function.update (Function.update (Function.update s 38 (s i)) dst
        (Function.update s 38 (s i) dst ++ MultiTapeTM.frame (Function.update s 38 (s i) 38))) 38 []=next := by
      funext j;by_cases j=38 <;> by_cases j=dst <;> simp_all [next,Function.update_apply]
    rw [same,ih next (by simp [next,Ne.symm distinct,clean]) (fun k hk => safe k (by simp [hk]))
      (by intro k hk;have nn := (safe k (by simp [hk])).1;simpa [next,nn] using fit k (by simp [hk]))]
    have map : is.map next=is.map s :=
      List.map_congr_left (fun k hk => by simp [next,(safe k (by simp [hk])).1])
    simp [next,map,encodeTuple_cons,List.append_assoc]

structure Wire where
  dst : Reg
  fields : List Reg

def write (B : ℕ) (a : Wire) := .prim (.clear a.dst) ⨾ frames B a.dst a.fields
def assign (a : Wire) (s : Store 42) := Function.update s a.dst (encodeTuple (a.fields.map s))
def Safe (a : Wire) := a.dst≠38 ∧ ∀ i∈a.fields,i≠a.dst ∧ i≠38

theorem write_run (B : ℕ) (a : Wire) (s : Store 42) (h : Safe a) (hc : s 38=[])
    (hs : ∀ i∈a.fields,(s i).length≤B) : (write B a).run s=assign a s := by
  simp only [write,run_seq,run_prim,Prim.apply]
  rw [frames_run B _ _ _ h.1 (by simp [Ne.symm h.1,hc]) h.2
    (fun i hi => by simpa [(h.2 i hi).1] using hs i hi)]
  have e : a.fields.map (Function.update s a.dst [])=a.fields.map s :=
    List.map_congr_left (fun i hi => by simp [(h.2 i hi).1])
  simp [assign,e]

def code (B : ℕ) : List Wire → Prog 42
  | [] => Prog.nop 0
  | a::as => write B a ⨾ code B as

def eval : List Wire → Store 42 → Store 42
  | [],s => s
  | a::as,s => eval as (assign a s)

def Fits (B : ℕ) : List Wire → Store 42 → Prop
  | [],_ => True
  | a::as,s => (∀ i∈a.fields,(s i).length≤B) ∧ Fits B as (assign a s)

theorem run_code (B : ℕ) (as : List Wire) (s : Store 42) (safe : ∀ a∈as,Safe a)
    (hc : s 38=[]) (fits : Fits B as s) : (code B as).run s=eval as s := by
  induction as generalizing s with
  | nil => simp [code,eval,run_nop]
  | cons a as ih =>
    have h := safe a (by simp)
    rw [code,run_seq,write_run B a s h hc fits.1]
    exact ih _ (fun b hb => safe b (by simp [hb])) (by simp [assign,Ne.symm h.1,hc]) fits.2

def count (B : ℕ) (as : List Wire) := 1+(as.map (fun a => a.fields.length*(5*B+3)+2)).sum

theorem shape (B : ℕ) (as : List Wire) :
    (code B as).LoopFree ∧ (code B as).CoinFree ∧ (code B as).pcount=count B as := by
  induction as with
  | nil => simp [code,count,Prog.nop,LoopFree,CoinFree,coinFreeB,pcount]
  | cons a as ih =>
    obtain ⟨lf,cf,ct⟩ := frames_shape B a.dst a.fields
    exact ⟨⟨⟨trivial,lf⟩,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq (SchnorrM.SchnorrImpl.cf_seq rfl cf) ih.2.1,
      by simp [code,write,pcount,ct,ih.2.2,count];omega⟩

end Foundations.ThresholdPacketWiring
