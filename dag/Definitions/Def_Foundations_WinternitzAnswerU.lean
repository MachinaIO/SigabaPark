import Definitions.Def_Foundations_WinternitzRead
import Definitions.Def_Foundations_Winternitz_EncoderMachine

/-! # Reading the Winternitz simulated signature for encoder-supplied counts -/
namespace Foundations.WinternitzAnswerU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR Foundations.WinternitzRead Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def address (p : Params) (j i c : ℕ) :=
  i*(p.iters+1)+(if i=chainOf p j then c-levelOf p j else c)
def miss (p : Params) (j i c : ℕ) : Bool := decide (i=chainOf p j ∧ c<levelOf p j)
def flag (b : Bool) : List Bool := if b then [true] else []
def targets (p : Params) (j : ℕ) (tbl : List (List Bool)) (i : ℕ) (cs : List ℕ) :=
  (List.range cs.length).map fun k => tbl.getD (address p j (i+k) (cs.getD k 0)) []
def blocked (p : Params) (j i : ℕ) (cs : List ℕ) : Bool :=
  (List.range cs.length).any fun k => miss p j (i+k) (cs.getD k 0)

theorem targets_cons (p : Params) (j : ℕ) (tbl : List (List Bool)) (i c : ℕ) (cs : List ℕ) :
    targets p j tbl i (c::cs) = tbl.getD (address p j i c) [] :: targets p j tbl (i+1) cs := by
  simp only [targets,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.getD_cons_zero,Nat.add_zero]
  congr 1;apply List.map_congr_left;intro k _
  simp [Function.comp_apply,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem blocked_cons (p : Params) (j i c : ℕ) (cs : List ℕ) :
    blocked p j i (c::cs) = (miss p j i c || blocked p j (i+1) cs) := by
  simp [blocked,List.range_succ_eq_map,List.any_map,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem address_lt (p : Params) (j i c : ℕ) (hi : i<p.chains) (hc : c≤p.iters) :
    address p j i c<p.chains*(p.iters+1) := by
  apply idx_lt p hi;split <;> omega

def box (s : Store 42) (cs : List ℕ) (pre : List Bool) (b : Bool) :=
  Function.update (Function.update (Function.update (Function.update s 1 (countsWord cs)) 8 pre) 7 (flag b)) 30 []

def mark (b : Bool) : Prog 42 := if b then putW 7 [true] else Prog.nop 7
def action (p : Params) (j i c : ℕ) := read p.len (some (address p j i c)) ⨾ mark (miss p j i c)
def one (p : Params) (j i : ℕ) :=
  rdN (30 : Fin 42) 1 39 (p.iters+1) ⨾ dispatch 30 (action p j i) 0 p.iters

theorem one_run (p : Params) (j i c : ℕ) (cs : List ℕ) (tbl : List (List Bool)) (s : Store 42)
    (pre : List Bool) (b : Bool) (hi : i<p.chains) (hc : c≤p.iters) (ht : tbl.length=p.chains*(p.iters+1))
    (hw : ∀ z∈tbl,z.length=p.len) (h2 : s 2=encodeTuple tbl) (h12 : s 12=[]) (h13 : s 13=[]) (h39 : s 39=[]) :
    run (one p j i) (box s (c::cs) pre b)=box s cs
      (pre++MultiTapeTM.frame (tbl.getD (address p j i c) [])) (b || miss p j i c) := by
  let a := box s (c::cs) pre b
  let u := Function.update (Function.update a 30 (unary c)) 1 (countsWord cs)
  have h : run (rdN 30 1 39 (p.iters+1)) a=u := by
    rw [run_rdN (by decide) (by decide) (by decide) (unary c) (countsWord cs) _ _ (by rfl)
      (by simpa [a,box] using h39) (by simp [unary];omega)]
    simp [u,a,box]
  have e : Function.update u 30 []=box s cs pre b := by
    funext v
    by_cases h1 : v=1 <;> by_cases h30 : v=30 <;> simp_all [u,a,box,Function.update_apply]
  change run (one p j i) a=_
  rw [one,run_seq,h,dispatch_run _ _ _ _ c _ hc (by simp [u]),Nat.zero_add,e,action,run_seq,
    read_run p.len _ tbl [] _ (by
      intro z hz;cases hz;rw [ht];exact address_lt p j i c hi hc) hw (by simp) (by simpa [box] using h2) (by simpa [box] using h13) (by simpa [box] using h12)]
  · cases hm : miss p j i c <;> simp [mark,hm,run_nop,run_putW,source,box,flag]
    all_goals funext v;by_cases h7 : v=7 <;> by_cases h8 : v=8 <;> by_cases h30 : v=30 <;>
      simp_all [Function.update_apply,flag]

def rounds (p : Params) (j i : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 7
  | k+1 => one p j i ⨾ rounds p j (i+1) k

theorem rounds_run (p : Params) (j i : ℕ) (cs : List ℕ) (tbl : List (List Bool)) (s : Store 42)
    (pre : List Bool) (b : Bool) (hi : i+cs.length≤p.chains) (hc : ∀ c∈cs,c≤p.iters)
    (ht : tbl.length=p.chains*(p.iters+1)) (hw : ∀ z∈tbl,z.length=p.len)
    (h2 : s 2=encodeTuple tbl) (h12 : s 12=[]) (h13 : s 13=[]) (h39 : s 39=[]) :
    run (rounds p j i cs.length) (box s cs pre b)=
      box s [] (pre++encodeTuple (targets p j tbl i cs)) (b || blocked p j i cs) := by
  induction cs generalizing i pre b with
  | nil => simp [rounds,run_nop,targets,blocked,encodeTuple_nil]
  | cons c cs ih =>
    simp only [List.length_cons] at hi ⊢
    rw [rounds,run_seq,one_run p j i c cs tbl s pre b (by omega) (hc _ (by simp)) ht hw h2 h12 h13 h39,
      ih (i+1) _ _ (by omega) (fun z hz => hc z (by simp [hz])),targets_cons,blocked_cons]
    simp [encodeTuple_cons,List.append_assoc,Bool.or_assoc]

theorem blocked_iff (p : Params) (j : ℕ) (cs : List ℕ) :
    (decide (cs.length≤chainOf p j) || blocked p j 0 cs)=decide (cs.getD (chainOf p j) 0 < levelOf p j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,blocked,List.any_eq_true,List.mem_range,miss,Nat.zero_add]
  constructor
  · rintro (ho|⟨i,hi,h⟩)
    · rw [List.getD_eq_default _ _ ho];simp [levelOf]
    · exact h.1 ▸ h.2
  · intro hb
    by_cases hi : cs.length≤chainOf p j
    · exact Or.inl hi
    · exact Or.inr ⟨_,by omega,rfl,hb⟩

theorem targets_eq (p : Params) (j : ℕ) (tbl : List (List Bool)) (cs : List ℕ) (hl : cs.length=p.chains) :
    targets p j tbl 0 cs = (List.range p.chains).map fun i =>
      if i=chainOf p j then tbl.getD (i*(p.iters+1)+(cs.getD i 0-levelOf p j)) []
      else tbl.getD (i*(p.iters+1)+cs.getD i 0) [] := by
  unfold targets;rw [hl];apply List.map_congr_left;intro i _;by_cases h : i=chainOf p j <;> simp [address,h]

def emit (p : Params) (j B : ℕ) : Prog 42 :=
  putW 7 (flag (decide (p.chains≤chainOf p j))) ⨾ rounds p j 0 p.chains ⨾
    .ifBlank 7 (Prog.nop 8) (.prim (.clear 8)) ⨾ frmL 41 B [8,11]

theorem emit_run (p : Params) (P : List Bool → List ℕ) (j B : ℕ) (s : Store 42) (tbl : List (List Bool))
    (m ns : List Bool) (hc : (P m).length=p.chains) (hd : ∀ c∈P m,c≤p.iters)
    (ht : tbl.length=p.chains*(p.iters+1)) (hw : ∀ z∈tbl,z.length=p.len)
    (h1 : s 1=countsWord (P m)) (h2 : s 2=encodeTuple tbl) (h8 : s 8=[]) (h30 : s 30=[])
    (h12 : s 12=[]) (h13 : s 13=[]) (h39 : s 39=[]) (h41 : s 41=[]) (h11 : s 11=ns)
    (hb : ns.length≤B) (hwB : p.chains*(2*p.len+1)≤B) :
    run (emit p j B) s 41=encodeTuple [simAnsT p P j tbl m,ns] := by
  classical
  let b := decide (p.chains≤chainOf p j)
  let vv := targets p j tbl 0 (P m)
  have he : Function.update s 7 (flag b)=box s (P m) [] b := by
    funext i;by_cases a : i=1 <;> by_cases b' : i=7 <;> by_cases c : i=8 <;> by_cases d : i=30 <;>
      simp_all [box,Function.update_apply]
  have hh : (encodeTuple vv).length ≤ B := by
    have hlen : vv.length=p.chains := by simp [vv,targets,hc]
    rw [Glue.length_encodeTuple_eq _ p.len (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have hi' := List.mem_range.mp hi
      have hh := address_lt p j (0+i) ((P m).getD i 0) (by omega) (by
        rw [List.getD_eq_getElem _ _ hi'];exact hd _ (List.getElem_mem _))
      rw [List.getD_eq_getElem _ _ (ht ▸ hh)]
      exact hw _ (List.getElem_mem _)),hlen]
    exact hwB
  have h := rounds_run p j 0 (P m) tbl s [] b (by omega) hd ht hw h2 h12 h13 h39
  rw [hc,List.nil_append] at h
  have hbad : (b || blocked p j 0 (P m))=decide (Needs p P j m) := by
    simpa [b,hc,Needs] using blocked_iff p j (P m)
  rw [hbad] at h
  rw [emit,run_seq,run_putW,he,run_seq,h,run_seq,run_ifBlank]
  by_cases bad : Needs p P j m
  · simp only [bad,decide_true,flag,ite_true,box,Function.update_of_ne (by decide : (7 : Fin 42) ≠ 30),
      Function.update_self,List.cons_ne_nil,ite_false,run_prim]
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> simp [Prim.apply,h11,hb])]
    simp [simAnsT,bad,h11,h41,Prim.apply]
  · simp only [bad,decide_false,flag,Bool.false_eq_true,ite_false,box,
      Function.update_of_ne (by decide : (7 : Fin 42) ≠ 30),Function.update_self,ite_true,run_nop]
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> simp [h11,hb,show (encodeTuple (targets p j tbl 0 (P m))).length≤B from hh])]
    simp [simAnsT,bad,targets_eq p j tbl _ hc,h41,h11]

theorem lf_action (p : Params) (j i c : ℕ) : (action p j i c).LoopFree := by
  refine ⟨lf_read ..,?_⟩;unfold mark;split <;> first | exact loopFree_putW .. | trivial
theorem cf_action (p : Params) (j i c : ℕ) : (action p j i c).CoinFree := by
  have h := cf_read p.len (some (address p j i c))
  have h' : (mark (miss p j i c)).CoinFree := by unfold mark;split <;> first | exact coinFree_putW .. | rfl
  simpa [action,CoinFree,coinFreeB] using And.intro h h'
theorem lf_one (p : Params) (j i : ℕ) : (one p j i).LoopFree := ⟨lf_rdN ..,lf_dispatch _ _ (lf_action p j i) ..⟩
theorem cf_one (p : Params) (j i : ℕ) : (one p j i).CoinFree := by
  simpa [one,CoinFree,coinFreeB] using And.intro (cf_rdN (30 : Fin 42) 1 39 (p.iters+1))
    (cf_dispatch 30 _ (cf_action p j i) 0 p.iters)
theorem lf_rounds (p : Params) (j i k : ℕ) : (rounds p j i k).LoopFree := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih => exact ⟨lf_one ..,ih _⟩
theorem cf_rounds (p : Params) (j i k : ℕ) : (rounds p j i k).CoinFree := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simpa [rounds,CoinFree,coinFreeB] using And.intro (cf_one p j i) (ih (i+1))
theorem lf_emit (p : Params) (j B : ℕ) : (emit p j B).LoopFree :=
  ⟨loopFree_putW ..,lf_rounds ..,⟨trivial,trivial⟩,lf_frmL ..⟩
theorem cf_emit (p : Params) (j B : ℕ) : (emit p j B).CoinFree := by
  have h := cf_rounds p j 0 p.chains
  have h' := coinFree_putW (7 : Fin 42) (flag (decide (p.chains≤chainOf p j)))
  have h'' := cf_frmL 41 B [8,11]
  simp only [CoinFree] at *
  simp [emit,Prog.nop,coinFreeB,h,h',h'']

def rowCost (p : Params) := 8*(p.iters+1)+2+(p.iters+1)*(readCost p.len (p.chains*(p.iters+1))+4)
theorem count_one (p : Params) (j i : ℕ) (hi : i<p.chains) : pcount (one p j i)≤rowCost p := by
  have h : ∀ c,0≤c → c≤0+p.iters → pcount (action p j i c)≤readCost p.len (p.chains*(p.iters+1))+2 := by
    intro c _ hc
    have h := read_count p.len (p.chains*(p.iters+1)) (some (address p j i c)) (by
      intro z hz;cases hz;exact address_lt p j i c hi (by omega))
    unfold action mark;split <;> simp [Prog.nop,pcount,pcount_putW] <;> omega
  have h' := count_dispatch 30 _ 0 p.iters _ h
  rw [show readCost p.len (p.chains*(p.iters+1))+2+2 = readCost p.len (p.chains*(p.iters+1))+4 by omega] at h'
  simp only [one,pcount,pcount_rdN,rowCost];omega
theorem count_rounds (p : Params) (j i k : ℕ) (hi : i+k≤p.chains) :
    pcount (rounds p j i k) ≤ k*rowCost p+1 := by
  induction k generalizing i with
  | zero => simp [rounds,Prog.nop,pcount]
  | succ k ih =>
    have h := ih (i+1) (by omega)
    have h' := count_one p j i (by omega)
    simp only [rounds,pcount,Nat.succ_mul];omega

def emitCost (p : Params) (B : ℕ) := 2+(p.chains*rowCost p+1)+3+(2*(5*B+2)+1)
theorem count_emit (p : Params) (j B : ℕ) : pcount (emit p j B)≤emitCost p B := by
  have h := count_rounds p j 0 p.chains (by omega)
  have hf : (flag (decide (p.chains≤chainOf p j))).length≤1 := by unfold flag;split <;> simp
  simp only [emit,emitCost,Prog.nop,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
  omega

end Foundations.WinternitzAnswerU
