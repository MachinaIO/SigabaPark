import Definitions.Def_Foundations_SlotEnumeration
import Definitions.Def_Foundations_ClockCache
/-! Boneh–Shoup §18.5.1. The runtime input contains the decision bit, current slot, submitted token, and previous cache. Tagged records have fixed-width slot and token payloads. Both accepted and rejected submissions prune expired records. Cost is independent of the elapsed time since the epoch. -/
namespace Foundations.CacheTransition
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev Word := List Bool
/-- Scan equally sized timestamp words on tape 11. Tape 7 holds the timestamp to find. -/
def seek (w : ℕ) : ℕ → Prog 42
  | 0 => putW 14 [false]
  | n+1 => putW 12 [] ⨾ mvL 12 11 w ⨾ .prim (.eq 12 7 14) ⨾
      .ifBit 14 (putW 14 [true]) (seek w n)
def seekOut (w : ℕ) (xs : List ℕ) (s : Store 42) := run (seek w xs.length) s
theorem seek_law (w : ℕ) (xs : List ℕ) (s : Store 42) (q : Word)
    (src : s 11=xs.flatMap (toBits w)) (query : s 7=q) :
    (seekOut w xs s 14=[decide (q∈xs.map (toBits w))]) ∧
    ∀ j : Fin 42, j≠11 → j≠12 → j≠14 → seekOut w xs s j=s j := by
  induction xs generalizing s with
  | nil =>
    constructor
    · simp [seekOut,seek,run_putW]
    · intro j _ _ hj;simp [seekOut,seek,run_putW,hj]
  | cons a xs ih =>
    let b := toBits w a
    let tail := xs.flatMap (toBits w)
    have take : (b++tail).take w=b := by simpa [b] using List.take_left b tail
    have drop : (b++tail).drop w=tail := by simpa [b] using List.drop_left (l₁:=b) (l₂:=tail)
    have src' : s 11=b++tail := by simpa [b,tail] using src
    let u : Store 42 := Function.update (Function.update (Function.update s 12 b) 11 tail) 14 [decide (b=q)]
    have step : run (.prim (.eq 12 7 14)) (run (mvL 12 11 w) (run (putW 12 []) s))=u := by
      rw [run_mvL (show (12:Fin 42)≠11 by decide),run_putW]
      funext j;by_cases h : j=12 <;> by_cases g : j=11 <;> by_cases k : j=14 <;>
        simp [run_prim,Prim.apply,u,Function.update_apply,h,g,k,src',take,drop,query]
    simp only [seekOut,List.length_cons,seek,run_seq,step,run_ifBit]
    by_cases eq : b=q
    · have eg : q=toBits w a := eq.symm
      constructor
      · simp [u,hd,eq,run_putW,eg]
      · intro j hj hk hl;simp [u,hd,eq,run_putW,hj,hk,hl]
    · have tailLaw := ih u (by simp [u,tail]) (by simp [u,query])
      have eg : q≠toBits w a := Ne.symm eq
      have flag : hd (u 14)=false := by simp [u,eq,hd]
      simp only [flag,Bool.false_eq_true,ite_false,List.map_cons,List.mem_cons,eg,false_or]
      exact ⟨tailLaw.1,fun j hj hk hl => (tailLaw.2 j hj hk hl).trans (by simp [u,hj,hk,hl])⟩

def record (w : ℕ) (e : ℕ × Word) := true :: (toBits w e.1 ++ e.2)
def records (w : ℕ) (h : ClockOTP.History Word) := h.flatMap (record w)
def filterP (w m n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 0
  | r+1 =>
    (.ifBit 0 (.prim (.tail 0) ⨾ putW 7 [] ⨾ mvL 7 0 w ⨾ putW 8 [] ⨾ mvL 8 0 m ⨾
      .prim (.copy 11 10) ⨾ seek w n ⨾
      .ifBit 14 (.prim (.snoc 41 true) ⨾ mvL 41 7 w ⨾ mvL 41 8 m) (Prog.nop 0))
      (Prog.nop 0)) ⨾ filterP w m n r

def keep (w : ℕ) (xs : List ℕ) (e : ℕ × Word) := decide (toBits w e.1∈xs.map (toBits w))
theorem filter_run (w m : ℕ) (xs : List ℕ) (r : ℕ) (h : ClockOTP.History Word) (s : Store 42)
    (cap : h.length≤r) (sizes : ∀ e∈h,e.2.length=m) (src : s 0=records w h)
    (table : s 10=xs.flatMap (toBits w)) :
    run (filterP w m xs.length r) s 41=s 41 ++ records w (h.filter (keep w xs)) := by
  induction r generalizing h s with
  | zero =>
    have e : h=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,filterP,run_nop,records]
  | succ r ih =>
    cases h with
    | nil =>
      have empty : s 0=[] := by simpa [records] using src
      simp [filterP,run_seq,run_ifBit,empty,hd,run_nop,ih [] s (by simp) (by simp) src table,records]
    | cons e h =>
      let b := toBits w e.1
      let v := e.2
      let rest := records w h
      have start : s 0=true::(b++v++rest) := by simpa [records,record,b,v,rest,List.append_assoc] using src
      have vlen : v.length=m := sizes e (.head _)
      have takeB : (b++(v++rest)).take w=b := by simpa [b] using List.take_left b (v++rest)
      have dropB : (b++(v++rest)).drop w=v++rest := by simpa [b] using List.drop_left (l₁:=b) (l₂:=v++rest)
      have takeV : (v++rest).take m=v := by rw [←vlen,List.take_left]
      have dropV : (v++rest).drop m=rest := by rw [←vlen,List.drop_left]
      let u : Store 42 := Function.update (Function.update (Function.update (Function.update s 7 b) 8 v) 0 rest) 11 (s 10)
      have pre : run (.prim (.copy 11 10)) (run (mvL 8 0 m) (run (putW 8 []) (run (mvL 7 0 w)
          (run (putW 7 []) (run (.prim (.tail 0)) s))))) = u := by
        simp only [run_prim,Prim.apply,run_putW,run_mvL (show (8:Fin 42)≠0 by decide),run_mvL (show (7:Fin 42)≠0 by decide)]
        funext j;by_cases h0 : j=0 <;> by_cases h7 : j=7 <;> by_cases h8 : j=8 <;> by_cases h11 : j=11 <;>
          simp [u,Function.update_apply,h0,h7,h8,h11,start,List.append_assoc,takeB,dropB,takeV,dropV]
      let t := seekOut w xs u
      have scan := seek_law w xs u b (by simp [u,table]) (by simp [u])
      have at0 : t 0=rest := (scan.2 0 (by decide) (by decide) (by decide)).trans (by simp [u])
      have at7 : t 7=b := (scan.2 7 (by decide) (by decide) (by decide)).trans (by simp [u])
      have at8 : t 8=v := (scan.2 8 (by decide) (by decide) (by decide)).trans (by simp [u])
      have at10 : t 10=xs.flatMap (toBits w) := (scan.2 10 (by decide) (by decide) (by decide)).trans (by simp [u,table])
      have out : t 41=s 41 := (scan.2 41 (by decide) (by decide) (by decide)).trans (by simp [u])
      have room : h.length≤r := by simpa using cap
      have hz : ∀ z∈h,z.2.length=m := fun z hz => sizes z (.tail _ hz)
      simp only [filterP,run_seq,run_ifBit,start,hd,ite_true,pre]
      change (filterP w m xs.length r).run (if hd (t 14) then
        run (.prim (.snoc 41 true) ⨾ mvL 41 7 w ⨾ mvL 41 8 m) t else run (Prog.nop 0) t) 41 = _
      have flag : t 14=[decide (b∈xs.map (toBits w))] := scan.1
      by_cases yes : b∈xs.map (toBits w)
      · simp only [flag,yes,decide_true,hd,List.headD_cons,ite_true,run_seq,run_prim,Prim.apply,run_mvL (show (41:Fin 42)≠7 by decide),run_mvL (show (41:Fin 42)≠8 by decide)]
        rw [ih h _ room hz (by simpa using at0) (by simpa using at10)]
        simp [keep,←show toBits w e.1=b from rfl,yes,records,record,b,v,at7,at8,out,
          List.take_of_length_le (show b.length≤w by simp [b]),List.take_of_length_le vlen.le,List.append_assoc]
      · simp only [flag,yes,decide_false,hd,List.headD_cons,Bool.false_eq_true,ite_false,run_nop]
        rw [ih h _ room hz at0 at10,out]
        have miss : keep w xs e=false := by simpa [keep,b] using yes
        rw [List.filter_cons_of_neg (by simpa using miss)]
theorem borrow_pres (w : ℕ) (s : Store 42) (j : Fin 42) (j1 : j≠1) (j2 : j≠2) :
    run (SlotEnumeration.borrow w) s j=s j := by
  induction w generalizing s with
  | zero => simp [SlotEnumeration.borrow,run_nop]
  | succ w ih =>
    rw [SlotEnumeration.borrow,run_ifBit];split <;>
      simp [run_seq,run_prim,Prim.apply,run_mvL (show (2:Fin 42)≠1 by decide),ih,j1,j2]
theorem descend_pres (w n : ℕ) (s : Store 42) (j : Fin 42)
    (j1 : j≠1) (j2 : j≠2) (j3 : j≠3) (j5 : j≠5) (j41 : j≠41) :
    run (SlotEnumeration.descend w n) s j=s j := by
  induction n generalizing s with
  | zero => simp [SlotEnumeration.descend,run_nop]
  | succ n ih =>
    simp only [SlotEnumeration.descend,run_seq,ih,run_ifBit]; split <;>
      simp [run_seq,run_nop,run_prim,Prim.apply,run_putW,run_mvL (show (41:Fin 42)≠3 by decide),
        borrow_pres _ _ j j1 j2,j1,j2,j3,j5,j41]

def prefixP (w m : ℕ) : Prog 42 :=
  .prim (.copy 15 0) ⨾ .prim (.tail 0) ⨾ mvL 1 0 w ⨾ .prim (.copy 9 1) ⨾ mvL 8 0 m ⨾ putW 4 (toBits w 0)
def headP (w m : ℕ) : Prog 42 :=
  .ifBit 15 (.prim (.snoc 41 true) ⨾ mvL 41 9 w ⨾ mvL 41 8 m) (Prog.nop 0)
def program (w m c r : ℕ) : Prog 42 :=
  prefixP w m ⨾ SlotEnumeration.descend w (2*c+1) ⨾ .prim (.copy 10 41) ⨾ putW 41 [] ⨾
  headP w m ⨾ filterP w m (2*c+1) r
def cap (w m r : ℕ) := (r+1)*(1+w+m)
noncomputable def machine (w m c r : ℕ) := boundedM (program w m c r) (cap w m r)

theorem seek_shape (w n : ℕ) : (seek w n).LoopFree ∧ (seek w n).CoinFree := by
  induction n with
  | zero => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
  | succ n ih =>
    refine ⟨⟨loopFree_putW ..,lf_mvL ..,trivial,loopFree_putW ..,ih.1⟩,?_⟩
    have m := cf_mvL (12:Fin 42) 11 w
    have e := ih.2
    simp only [CoinFree] at *
    simp [seek,coinFreeB,m,e,putW]
theorem filter_shape (w m n r : ℕ) : (filterP w m n r).LoopFree ∧ (filterP w m n r).CoinFree := by
  induction r with
  | zero => exact ⟨trivial,rfl⟩
  | succ r ih =>
    refine ⟨⟨⟨⟨trivial,loopFree_putW ..,lf_mvL ..,loopFree_putW ..,lf_mvL ..,trivial,(seek_shape ..).1,
      ⟨trivial,lf_mvL ..,lf_mvL ..⟩,trivial⟩,trivial⟩,ih.1⟩,?_⟩
    have a := cf_mvL (7:Fin 42) 0 w
    have b := cf_mvL (8:Fin 42) 0 m
    have d := cf_mvL (41:Fin 42) 7 w
    have f := cf_mvL (41:Fin 42) 8 m
    have g := (seek_shape w n).2
    have i := ih.2
    simp only [CoinFree] at *
    simp [filterP,coinFreeB,a,b,d,f,g,i,putW,Prog.nop]

theorem shape (w m c r : ℕ) : (program w m c r).LoopFree ∧ (program w m c r).CoinFree := by
  have l := (SlotEnumeration.loopFree w c).2.2.2
  have H := SlotEnumeration.coinFree w c
  have d : (SlotEnumeration.descend w (2*c+1)).CoinFree := by
    simpa [CoinFree,SlotEnumeration.program,coinFreeB,putW] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp H).2).2).2
  refine ⟨⟨⟨trivial,trivial,lf_mvL ..,trivial,lf_mvL ..,loopFree_putW ..⟩,l,trivial,loopFree_putW ..,
    ⟨⟨trivial,lf_mvL ..,lf_mvL ..⟩,trivial⟩,(filter_shape ..).1⟩,?_⟩
  have f := (filter_shape w m (2*c+1) r).2
  have a := cf_mvL (1:Fin 42) 0 w
  have b := cf_mvL (8:Fin 42) 0 m
  have e := cf_mvL (41:Fin 42) 9 w
  have g := cf_mvL (41:Fin 42) 8 m
  have z := coinFree_putW (4:Fin 42) (toBits w 0)
  simp only [CoinFree] at *
  simp [program,prefixP,headP,coinFreeB,d,f,a,b,e,g,z,Prog.nop,putW] at *

theorem records_len (w m : ℕ) (h : ClockOTP.History Word) (sizes : ∀ e∈h,e.2.length=m) :
    (records w h).length=h.length*(1+w+m) := by
  induction h with
  | nil => simp [records]
  | cons e h ih =>
    change (record w e ++ records w h).length=_
    rw [List.length_append,ih (fun z hz => sizes z (.tail _ hz))]
    simp [record,sizes e (.head _),Nat.succ_mul];omega

theorem age_filter (w i c : ℕ) (h : ClockOTP.History Word) (hi : i<2^w) (past : ∀ e∈h,e.1 ≤ i) :
    h.filter (keep w (SlotEnumeration.slots i (2*c+1))) = ClockOTP.prune i c h := by
  unfold ClockOTP.prune
  apply List.filter_congr
  intro e he
  have old := past e he
  simp only [keep,decide_eq_decide,List.mem_map]
  constructor
  · rintro ⟨a,mem,eq⟩
    obtain ⟨lo,up⟩ := (SlotEnumeration.membership ..).mp mem
    have := (SchnorrM.SchnorrImpl.toBits_inj (up.trans_lt hi) (old.trans_lt hi)).mp eq
    omega
  · intro live
    exact ⟨e.1,(SlotEnumeration.membership ..).mpr ⟨by omega,old⟩,rfl⟩

theorem slots_len (a n : ℕ) : (SlotEnumeration.slots a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [SlotEnumeration.slots,ih]

theorem law (w m c r i : ℕ) (b : Bool) (v : Word) (h : ClockOTP.History Word)
    (hi : i<2^w) (hv : v.length=m) (room : h.length≤r) (sizes : ∀ e∈h,e.2.length=m)
    (past : ∀ e∈h,e.1 ≤ i) :
    (machine w m c r).run (b :: (toBits w i ++ v ++ records w h)) =
      PMF.pure (records w (if b then (i,v)::ClockOTP.prune i c h else ClockOTP.prune i c h)) := by
  let bits := toBits w i
  let hist := records w h
  let x := b :: (bits ++ v ++ hist)
  have xl : x.length≤cap w m r+1 := by
    have := Nat.mul_le_mul_right (1+w+m) room
    simp [x,bits,hist,cap,hv,records_len w m h sizes,Nat.add_mul]; omega
  change (machine w m c r).run x=_
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le xl]
  let s := run (prefixP w m) (inputStore (0:Fin 42) x)
  have ta : (bits++(v++hist)).take w=bits := by simpa [bits] using List.take_left bits (v++hist)
  have dr : (bits++(v++hist)).drop w=v++hist := by simpa [bits] using List.drop_left (l₁:=bits) (l₂:=v++hist)
  have tv : (v++hist).take m=v := by rw [←hv,List.take_left]
  have dv : (v++hist).drop m=hist := by rw [←hv,List.drop_left]
  have init : s 0=hist ∧ s 1=bits ∧ s 4=toBits w 0 ∧ s 8=v ∧ s 9=bits ∧ s 15=x ∧ s 41=[] := by
    simp [s,prefixP,run_seq,run_prim,Prim.apply,run_putW,run_mvL (show (1:Fin 42)≠0 by decide),
      run_mvL (show (8:Fin 42)≠0 by decide),x,inputStore,List.append_assoc,ta,dr,tv,dv]
  obtain ⟨s0,s1,s4,s8,s9,s15,s41⟩ := init
  let xs := SlotEnumeration.slots i (2*c+1)
  let d := run (SlotEnumeration.descend w (2*c+1)) s
  have d41 : d 41=xs.flatMap (toBits w) := by
    simpa [d,xs,s41,SlotEnumeration.encode] using SlotEnumeration.descend_run w (2*c+1) i s hi s1 s4
  let u : Store 42 := Function.update (Function.update d 10 (d 41)) 41 []
  let t := run (headP w m) u
  have fixed (j : Fin 42) (a : j≠1) (b : j≠2) (c : j≠3) (e : j≠5) (f : j≠41) :
      d j=s j := descend_pres _ _ _ j a b c e f
  have u0 : u 0=hist := (fixed 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s0
  have u8 : u 8=v := (fixed 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s8
  have u9 : u 9=bits := (fixed 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s9
  have u15 : u 15=x := (fixed 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s15
  have u10 : u 10=xs.flatMap (toBits w) := by simpa [u] using d41
  have out : u 41=[] := by simp [u]
  have ready : t 0=hist ∧ t 10=xs.flatMap (toBits w) ∧ t 41=(if b then record w (i,v) else []) := by
    cases b <;> simp [t,headP,run_ifBit,u15,x,hd,run_nop,run_seq,run_prim,Prim.apply,
      run_mvL (show (41:Fin 42)≠9 by decide),run_mvL (show (41:Fin 42)≠8 by decide),
      u0,u8,u9,u10,out,record,bits,List.take_of_length_le hv.le,List.take_of_length_le (show (toBits w i).length≤w by simp)]
  change PMF.pure (run (filterP w m (2*c+1) r) t 41)=_
  rw [← slots_len i (2*c+1)]
  rw [filter_run w m xs r h t room sizes ready.1 ready.2.1,ready.2.2,age_filter w i c h hi past]
  cases b <;> simp [records]

theorem seek_count (w n : ℕ) : (seek w n).pcount ≤ 4+n*(2*w+12) := by
  induction n with
  | zero => simp [seek,pcount_putW]
  | succ n ih => simp [seek,pcount,pcount_putW,pcount_mvL];nlinarith

def perRecord (w m n : ℕ) := 4*w+4*m+40+n*(2*w+12)
theorem filter_count (w m n r : ℕ) : (filterP w m n r).pcount ≤ 1+r*perRecord w m n := by
  induction r with
  | zero => simp [filterP,Prog.nop,pcount]
  | succ r ih =>
    have h := seek_count w n
    simp [filterP,pcount,pcount_putW,pcount_mvL,Prog.nop]
    unfold perRecord at *
    nlinarith
def bound (w m c r : ℕ) := (GGMHM.KM+6*3^42*65*241)*
  (cap w m r + 6*w+4*m+40+(2*c+1)*SlotEnumeration.unitCost w+r*perRecord w m (2*c+1))^2
theorem cost (w m c r : ℕ) : (machine w m c r).cost ≤ bound w m c r := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have d := SlotEnumeration.descend_count w (2*c+1)
  have f := filter_count w m (2*c+1) r
  simp [program,prefixP,headP,pcount,pcount_putW,pcount_mvL,Prog.nop]
  nlinarith

end Foundations.CacheTransition
