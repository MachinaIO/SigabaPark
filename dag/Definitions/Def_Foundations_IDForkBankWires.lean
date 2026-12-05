import Definitions.Def_Foundations_IDPhysicalFork
import Definitions.Def_Foundations_IDCompiledCost

/-! # Adaptive challenge-bank routing (Boneh–Shoup, Lemma 19.17)
The first nomination supplies a unary word. At each public bank position
the corresponding selector bit chooses between two framed streams. Both
banks and the nomination are ordinary data on the tapes. -/
namespace Foundations.IDForkBankWires
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open Cascade.PacketRoute Yao.PrepWriter GGMHM GlueP
open IDNamedFork (W C)
open IDChallengeBankTape (answers)
def block (h i : ℕ) (tape : Fin 40) := slice tape (i*(2*h+1)) (2*h+1)
def pick (h i : ℕ) := test 1 i (block h i 2) (block h i 3)
def chunks (h : ℕ) : List ℕ → Writer
  | [] => lit []
  | i::is => cat (pick h i) (chunks h is)
def mixed (h r : ℕ) := chunks h (List.range r)
def capacity (r h : ℕ) := 8*(r+1)*(h+1)+3*r+6
noncomputable def stage (r h : ℕ) := route (capacity r h) [1,2,3] (mixed h r)
theorem segment {h : ℕ} (xs : List (C h)) (i : ℕ) (hi : i<xs.length) :
    ((answers xs).drop (i*(2*h+1))).take (2*h+1)=frame (List.ofFn xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have eq : answers (a::xs)=frame (List.ofFn a)++answers xs := by simp [answers,encodeTuple_cons]
    rw [eq]
    cases i with
    | zero =>
      simp only [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero]
      exact List.take_left' (by simp)
    | succ i =>
      rw [Nat.succ_mul i]
      simp only [List.getElem_cons_succ]
      rw [Nat.add_comm (i*(2*h+1)) (2*h+1),← List.drop_drop,List.drop_left' (by simp)]
      simpa using ih i (by simpa using hi)
theorem width {h : ℕ} (xs : List (C h)) : (answers xs).length=xs.length*(2*h+1) := by
  rw [answers,Glue.length_encodeTuple_eq _ h (by simp),List.length_map]
private theorem unary_bit (i j : ℕ) : hd ((unary j).drop i)=decide (i<j) := by
  simp only [unary,List.drop_replicate]
  cases eq : j-i with
  | zero => simp [hd,show ¬i<j by omega]
  | succ n => simp [hd,List.replicate_succ,show i<j by omega]
private theorem val_chunks (h : ℕ) (is : List ℕ) (e : Env) :
    (chunks h is).value e=is.flatMap fun i => (pick h i).value e := by
  induction is <;> simp [chunks,lit,cat, *]
theorem value {r h : ℕ} (v v' : Fin r → C h) (m : W) :
    (mixed h r).value (env (ld [1,2,3] [m,answers (List.ofFn v),answers (List.ofFn v')]))=
      answers (List.ofFn fun i => if hd (m.drop i.val) then v i else v' i) := by
  let e := env (ld [1,2,3] [m,answers (List.ofFn v),answers (List.ofFn v')])
  have flattenFrames (ws : List W) : encodeTuple ws=(ws.map frame).flatten := by
    induction ws <;> simp [encodeTuple_cons,encodeTuple_nil, *]
  have repr (u : Fin r → C h) : answers (List.ofFn u)=(List.ofFn fun i => frame (List.ofFn (u i))).flatten := by
    unfold answers;rw [flattenFrames];simp [List.map_ofFn,Function.comp_def]
  rw [repr (fun i => if hd (m.drop i.val) then v i else v' i)]
  change (mixed h r).value e=_
  have rr : List.range r=List.ofFn (fun i : Fin r => i.val) := by apply List.ext_getElem <;> simp
  rw [mixed,val_chunks,List.flatMap_def,rr,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have left := segment (List.ofFn v) i.val (by simp)
  have right := segment (List.ofFn v') i.val (by simp)
  simp only [List.getElem_ofFn] at left right
  change (pick h i.val).value e=_
  have h1 : e 1=m := by simp [e,env,ld,port,updApp]
  have h2 : e 2=answers (List.ofFn v) := by simp [e,env,ld,port,updApp]
  have h3 : e 3=answers (List.ofFn v') := by simp [e,env,ld,port,updApp]
  simp only [pick,test,block,slice,h1,h2,h3,left,right]
  split <;> rfl
theorem run {r h : ℕ} (v v' : Fin r → C h) (m : W) (hm : m.length≤r) :
    (stage r h).M.run (encodeTuple [m,answers (List.ofFn v),answers (List.ofFn v')])=
      PMF.pure (answers (List.ofFn fun i => if hd (m.drop i.val) then v i else v' i)) := by
  rw [stage,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [GGM.length_encodeTuple',width];unfold capacity;nlinarith),value]
theorem splice {r h : ℕ} (j : Fin r) (v v' : Fin r → C h) :
    (stage r h).M.run (encodeTuple [unary j,answers (List.ofFn v),answers (List.ofFn v')])=
      PMF.pure (answers (List.ofFn (Probability.Forking.splice j v v'))) := by
  rw [run _ _ _ (by simpa [unary] using j.isLt.le)]
  congr 3
  funext i
  simp only [unary_bit,decide_eq_true_eq,Probability.Forking.splice,Fin.lt_def]
theorem count (h r : ℕ) (is : List ℕ) (hi : ∀ i∈is,i≤r) :
    (chunks h is).bound≤1+is.length*(20*(r+1)*(h+1)+40*(h+1)) := by
  induction is with
  | nil => simp [chunks,lit]
  | cons a is ih =>
    have ha := hi a (by simp)
    have H := ih (fun i e => hi i (by simp [e]))
    simp only [chunks,cat,pick,test,block,slice,List.length_cons]
    have e := Nat.mul_le_mul_right (2*h+1) ha
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    nlinarith [Nat.mul_le_mul_right (r+1) (Nat.zero_le h)]
theorem cost (r h : ℕ) :
    (stage r h).M.cost≤GGMHM.KM*(capacity r h+3*(8*(capacity r h+1)+2)+
      2*(1+r*(20*(r+1)*(h+1)+40*(h+1)))+2)^2 := by
  apply (stage r h).cost.trans
  have hc := count h r (List.range r) (by intro i hi; exact (List.mem_range.mp hi).le)
  simp only [List.length_range] at hc
  unfold stage route mixed;dsimp;gcongr
end Foundations.IDForkBankWires
