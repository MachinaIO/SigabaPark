import Definitions.Def_Foundations_LiveCache
import Definitions.Def_Foundations_ClockBatch
import Definitions.Def_Foundations_TokenPrediction
/-! Boneh–Shoup §18.5.1. The final verifier scan accepts exactly a fresh submitted token that occurs among the current candidates. It preserves the remaining record order and prepends the current submission on acceptance. -/
namespace Foundations.ClockDecision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev Word := List Bool
/-- Search retained (timestamp,token) records for the proposed token, leaving the input state on tape 16. -/
def checkOld (w m : ℕ) : ℕ → Prog 42
  | 0 => putW 15 [false]
  | r+1 =>
    .ifBit 13 (.prim (.tail 13) ⨾ dropL 13 w ⨾ putW 12 [] ⨾ mvL 12 13 m ⨾ .prim (.eq 7 12 15) ⨾
      .ifBit 15 (putW 15 [true]) (checkOld w m r)) (putW 15 [false])
theorem check_shape (w m r : ℕ) : (checkOld w m r).LoopFree ∧ (checkOld w m r).CoinFree := by
  induction r with
  | zero => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
  | succ r ih =>
    constructor
    · exact ⟨⟨trivial,lf_dropL ..,loopFree_putW ..,lf_mvL ..,trivial,loopFree_putW ..,ih.1⟩,loopFree_putW ..⟩
    · have d := cf_dropL (13:Fin 42) w
      have v := cf_mvL (12:Fin 42) 13 m
      have old := ih.2
      simp only [CoinFree] at *
      simp [checkOld,coinFreeB,putW,d,v,old]
theorem check_law (w m r : ℕ) (h : ClockOTP.History Word) (v : Word) (s : Store 42)
    (cap : h.length≤r) (wd : ∀ e∈h,e.2.length=m) (src : s 13=CacheTransition.records w h) (query : s 7=v) :
    let t := run (checkOld w m r) s
    t 15=[decide (v∈h.map Prod.snd)] ∧ ∀ j : Fin 42,j≠12 → j≠13 → j≠15 → t j=s j := by
  induction r generalizing h s with
  | zero =>
    have e : h=[] := List.length_eq_zero_iff.mp (by omega)
    constructor
    · simp [e,checkOld,run_putW]
    · intro j _ _ hj;simp [checkOld,run_putW,hj]
  | succ r ih =>
    cases h with
    | nil =>
      have e : s 13=[] := by simpa [CacheTransition.records] using src
      constructor
      · simp [checkOld,run_ifBit,e,hd,run_putW]
      · intro j _ _ hj;simp [checkOld,run_ifBit,e,hd,run_putW,hj]
    | cons e h =>
      let rest := CacheTransition.records w h
      let y := e.2
      have yl : y.length=m := wd e (.head _)
      have a : s 13=true::(toBits w e.1 ++ (y++rest)) := by simpa [CacheTransition.records,CacheTransition.record,y,rest,List.append_assoc] using src
      have d : (toBits w e.1 ++ (y++rest)).drop w=y++rest := by simpa using List.drop_left (l₁:=toBits w e.1) (l₂:=y++rest)
      let u : Store 42 := Function.update (Function.update (Function.update s 12 y) 13 rest) 15 [decide (v=y)]
      have step : run (.prim (.eq 7 12 15)) (run (mvL 12 13 m) (run (putW 12 [])
          (run (dropL 13 w) (run (.prim (.tail 13)) s))))=u := by
        funext j;by_cases c : j=12 <;> by_cases b : j=13 <;> by_cases f : j=15 <;>
          simp [run_prim,Prim.apply,run_mvL (show (12:Fin 42)≠13 by decide),run_putW,run_dropL,
            u,c,b,f,a,query,d,←yl,Function.update_apply]
      have flag : hd (s 13)=true := by rw [a];rfl
      rw [checkOld,run_ifBit,if_pos flag]
      simp only [run_seq,step,run_ifBit]
      by_cases eq : v=y
      · have hit : v∈(e::h).map Prod.snd := List.mem_cons.mpr (.inl eq)
        constructor
        · simp [u,eq,y,run_putW,hd]
        · intro j a b c;simp [u,eq,run_putW,a,b,c,hd]
      · have miss : v≠e.2 := eq
        have recLaw :=  ih h u (by simpa using cap) (fun t ht => wd t (.tail _ ht)) (by simp [u,rest]) (by simp [u,query])
        have fl : (u 15).headD false=false := by simp [u,eq]
        simp only [hd,fl,Bool.false_eq_true,ite_false,List.map_cons,List.mem_cons,miss,false_or]
        exact ⟨recLaw.1,fun j a b c => (recLaw.2 j a b c).trans (by simp [u,a,b,c])⟩

theorem seek_values (m : ℕ) (ys : List Word) (v : Word) (s : Store 42)
    (width : ∀ y∈ys,y.length=m) (src : s 11=ys.flatten) (query : s 7=v) :
    let t := run (CacheTransition.seek m ys.length) s
    t 14=[decide (v∈ys)] ∧ ∀ j : Fin 42,j≠11 → j≠12 → j≠14 → t j=s j := by
  have eq : (ys.map val).map (toBits m)=ys := by
    rw [List.map_map]
    conv_rhs => rw [←List.map_id ys]
    apply List.map_congr_left
    intro x hx
    simpa only [Function.comp_apply,←width x hx,id_eq] using toBits_val x
  have r := CacheTransition.seek_law m (ys.map val) s v (by rw [List.flatMap_def,eq];exact src) query
  simpa only [eq,CacheTransition.seekOut,List.length_map] using r

def readP (w m n r : ℕ) : Prog 42 :=
  rdN 16 0 39 (r*(1+w+m)+1) ⨾ mvL 11 0 (n*m) ⨾ mvL 9 0 w ⨾ mvL 7 0 m ⨾
    .prim (.copy 13 16)
def acceptP (w m : ℕ) : Prog 42 :=
  putW 41 [true,true] ⨾ mvL 41 9 w ⨾ mvL 41 7 m
def finishP (w m n r : ℕ) : Prog 42 :=
  readP w m n r ⨾ CacheTransition.seek m n ⨾ checkOld w m r ⨾
    (.ifBit 15 (putW 41 [false]) (.ifBit 14 (acceptP w m) (putW 41 [false]))) ⨾
    mvL 41 16 (r*(1+w+m))
def capacity (w m n r : ℕ) := 2*(r*(1+w+m))+1+n*m+w+m
noncomputable def machine (w m n r : ℕ) := boundedM (finishP w m n r) (capacity w m n r)
theorem shape (w m n r : ℕ) : (finishP w m n r).LoopFree ∧ (finishP w m n r).CoinFree := by
  constructor
  · exact ⟨⟨lf_rdN ..,lf_mvL ..,lf_mvL ..,lf_mvL ..,trivial⟩,(CacheTransition.seek_shape ..).1,(check_shape ..).1,
      ⟨loopFree_putW ..,⟨loopFree_putW ..,lf_mvL ..,lf_mvL ..⟩,loopFree_putW ..⟩,lf_mvL ..⟩
  · have rd := cf_rdN (16:Fin 42) 0 39 (r*(1+w+m)+1)
    have a := cf_mvL (11:Fin 42) 0 (n*m)
    have b := cf_mvL (9:Fin 42) 0 w
    have c := cf_mvL (7:Fin 42) 0 m
    have d := cf_mvL (41:Fin 42) 9 w
    have e := cf_mvL (41:Fin 42) 7 m
    have f := cf_mvL (41:Fin 42) 16 (r*(1+w+m))
    have k := (CacheTransition.seek_shape m n).2
    have h := (check_shape w m r).2
    simp only [CoinFree] at *
    simp [finishP,readP,acceptP,coinFreeB,putW,rd,a,b,c,d,e,f,k,h]

def update (i : ℕ) (v : Word) (h : ClockOTP.History Word) (ys : List Word) :=
  if v∉h.map Prod.snd ∧ v∈ys then (true,(i,v)::h) else (false,h)
theorem run_machine (w m n r i : ℕ) (v : Word) (h : ClockOTP.History Word) (ys : List Word)
    (cap : h.length≤r) (yl : ys.length=n) (hv : v.length=m)
    (hw : ∀ e∈h,e.2.length=m) (yw : ∀ y∈ys,y.length=m) :
    (machine w m n r).run (frame (CacheTransition.records w h) ++ ys.flatten ++ toBits w i ++ v) =
      PMF.pure ((update i v h ys).1 :: CacheTransition.records w (update i v h ys).2) := by
  subst n
  let hist := CacheTransition.records w h
  let bits := toBits w i
  let y := ys.flatten
  let tail := y++(bits++v)
  have len : hist.length≤r*(1+w+m) := by
    rw [show hist.length=_ from CacheTransition.records_len w m h hw];exact Nat.mul_le_mul_right _ cap
  have ylen : y.length=ys.length*m := by
    change ys.flatten.length=_
    induction ys with
    | nil => simp
    | cons a ys ih => simp [ih (fun z hz => yw z (.tail _ hz)),yw a (.head _),Nat.succ_mul];omega
  have e1 : tail.take (ys.length*m)=y := by simp [tail,←ylen]
  have e2 : tail.drop (ys.length*m)=bits++v := by simp [tail,←ylen]
  have e3 : (bits++v).take w=bits := by simpa [bits] using List.take_left bits v
  have e4 : (bits++v).drop w=v := by simpa [bits] using List.drop_left (l₁:=bits) (l₂:=v)
  change (machine w m ys.length r).run (frame hist ++ y ++ bits ++ v)=_
  rw [List.append_assoc,List.append_assoc]
  change (machine w m ys.length r).run (frame hist ++ tail)=_
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by simp [capacity,tail,ylen,bits,hv];omega)]
  let s := run (readP w m ys.length r) (inputStore (0:Fin 42) (frame hist++tail))
  have loaded : s 16=hist ∧ s 7=v ∧ s 11=y ∧ s 9=bits ∧ s 13=hist := by
    have rd := run_rdN (show (16:Fin 42)≠0 by decide) (show (16:Fin 42)≠39 by decide) (show (0:Fin 42)≠39 by decide) hist tail (r*(1+w+m)+1) (inputStore 0 (frame hist++tail)) (by simp [inputStore]) (by simp [inputStore]) (by omega)
    simp only [s,readP,run_seq,rd,
      run_mvL (show (11:Fin 42)≠0 by decide),run_mvL (show (9:Fin 42)≠0 by decide),run_mvL (show (7:Fin 42)≠0 by decide),run_prim,Prim.apply]
    simp [inputStore,e1,e2,e3,e4,List.take_of_length_le hv.le]
  obtain ⟨h16,h7,h11,h9,h13⟩ := loaded
  let t := run (CacheTransition.seek m ys.length) s
  have se := seek_values m ys v s yw h11 h7
  let u := run (checkOld w m r) t
  have old := check_law w m r h v t cap hw ((se.2 13 (by decide) (by decide) (by decide)).trans h13)
    ((se.2 7 (by decide) (by decide) (by decide)).trans h7)
  have u7 : u 7=v := (old.2 7 (by decide) (by decide) (by decide)).trans ((se.2 7 (by decide) (by decide) (by decide)).trans h7)
  have u9 : u 9=bits := (old.2 9 (by decide) (by decide) (by decide)).trans ((se.2 9 (by decide) (by decide) (by decide)).trans h9)
  have u16 : u 16=hist := (old.2 16 (by decide) (by decide) (by decide)).trans ((se.2 16 (by decide) (by decide) (by decide)).trans h16)
  have u14 : u 14=[decide (v∈ys)] := (old.2 14 (by decide) (by decide) (by decide)).trans se.1
  have u15 : u 15=[decide (v∈h.map Prod.snd)] := old.1
  change PMF.pure (run (mvL 41 16 (r*(1+w+m))) (run (.ifBit 15 (putW 41 [false]) (.ifBit 14 (acceptP w m) (putW 41 [false]))) u) 41)=_
  have raw : (h.flatMap (CacheTransition.record w)).length≤r*(1+w+m) := len
  by_cases oldHit : v∈h.map Prod.snd <;> by_cases hit : v∈ys <;>
    simp [run_ifBit,u15,u14,oldHit,hit,hd,update,acceptP,run_putW,run_seq,u7,u9,u16,
      run_mvL (show (41:Fin 42)≠16 by decide),run_mvL (show (41:Fin 42)≠9 by decide),run_mvL (show (41:Fin 42)≠7 by decide),
      List.take_of_length_le len,List.take_of_length_le raw,List.take_of_length_le (show (toBits w i).length≤w by simp),List.take_of_length_le hv.le,bits,hist,CacheTransition.records,CacheTransition.record,List.append_assoc]
def bound (w m n r : ℕ) := TokenPrediction.wire (capacity w m n r) (finishP w m n r).pcount
theorem cost (w m n r : ℕ) : (machine w m n r).cost ≤ bound w m n r :=
  cost_boundedM_le _ (shape ..).1 _
end Foundations.ClockDecision
