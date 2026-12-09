import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_PRFOutputBlocksGenerator
import SigabaNeoStd.Machines.Prog.Words
/-! Boneh–Shoup Theorem 18.4, p. 735. The input state consists of the low w bits of the counter followed by the secret key. The output is a framed token followed by the next raw state. The compiled incrementer stores the carry in its control; the size of its expanded program is quadratic in the counter width. -/
namespace Foundations.CounterToken
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev Word := List Bool
def bump : ℕ → Prog 42
  | 0 => nop 2
  | w+1 => .ifBit 1 (.prim (.snoc 2 false) ⨾ .prim (.tail 1) ⨾ bump w)
      (.prim (.snoc 2 true) ⨾ .prim (.tail 1) ⨾ mvL 2 1 w)
theorem bump_shape (w : ℕ) : (bump w).LoopFree ∧ (bump w).CoinFree := by
  induction w with
  | zero => exact ⟨trivial,rfl⟩
  | succ w ih =>
    refine ⟨⟨⟨trivial,trivial,ih.1⟩,trivial,trivial,lf_mvL ..⟩,?_⟩
    have h := cf_mvL (2:Fin 42) 1 w
    have i := ih.2
    simp only [CoinFree] at *;simp [bump,coinFreeB,h,i]
theorem bump_run (w a : ℕ) (s : Store 42) (h : s 1=toBits w a) :
    run (bump w) s = Function.update (Function.update s 1 []) 2 (s 2 ++ toBits w (a+1)) := by
  induction w generalizing s a with
  | zero =>
    simp [toBits] at h
    funext j;by_cases hj : j=1 <;> by_cases h2 : j=2 <;> simp_all [bump,toBits,run_nop]
  | succ w ih =>
    rw [bump,run_ifBit,h,toBits]
    by_cases bit : a%2=1
    · simp only [bit,decide_true,hd,ite_true,run_seq,run_prim,Prim.apply]
      rw [ih (a/2) _ (by simp [h,toBits])]
      have b : (a+1)%2≠1 := by omega
      have d : (a+1)/2=a/2+1 := by omega
      funext j;by_cases h1 : j=1 <;> by_cases h2 : j=2 <;> simp_all [toBits,b,d,List.append_assoc]
    · simp only [bit,decide_false,hd,Bool.false_eq_true,ite_false,run_seq,run_prim,Prim.apply,run_mvL (show (2:Fin 42)≠1 by decide)]
      have b : (a+1)%2=1 := by omega
      have d : (a+1)/2=a/2 := by omega
      funext j;by_cases h1 : j=1 <;> by_cases h2 : j=2 <;> simp_all [toBits,b,d,List.append_assoc]

def count (w : ℕ) := w^2+6*w+1
theorem bump_size (w : ℕ) : (bump w).pcount ≤ count w := by
  induction w with
  | zero => decide
  | succ w ih =>
    simp only [bump,pcount,pcount_mvL]
    unfold count at *
    nlinarith

/-- The input is the little-endian counter followed by the unchanged secret key.
The leading frame of the output is a full PRF request. After it comes the raw
successor state, ready to be fed back into the generator. -/
def prepareP (pw : Word) (w κ : ℕ) : Prog 42 :=
  mvL 1 0 w ⨾ .prim (.copy 3 1) ⨾ .prim (.copy 4 0) ⨾
  putW 5 (frame pw) ⨾ frmN 5 4 κ ⨾ frmN 5 3 w ⨾
  frmN 41 5 (pw.length*2+2*κ+2*w+3) ⨾ bump w ⨾ mvL 41 2 w ⨾ mvL 41 0 κ
theorem prep_shape (pw : Word) (w κ : ℕ) : (prepareP pw w κ).LoopFree ∧ (prepareP pw w κ).CoinFree := by
  constructor
  · exact ⟨lf_mvL ..,trivial,trivial,loopFree_putW ..,lf_frmN ..,lf_frmN ..,lf_frmN ..,(bump_shape ..).1,lf_mvL ..,lf_mvL ..⟩
  · unfold prepareP
    repeat' first | exact cf_mvL .. | exact cf_frmN .. | exact coinFree_putW .. | exact (bump_shape _).2 | rfl | apply SchnorrM.SchnorrImpl.cf_seq
def arg (pw k x : Word) := encodeTuple [pw,k,x]
def capacity (pw : Word) (w κ : ℕ) := 4*pw.length+5*κ+5*w+7
noncomputable def prep (pw : Word) (w κ : ℕ) := boundedM (prepareP pw w κ) (w+κ)
noncomputable def issue (p : PRF.Params) (I : Impl PRF.sig) :=
  (prep (PRF.paramsWord p) p.inLen p.keyLen).andThenLin
    (Carry.onFirst (PRFOutputBlocks.Generator.evaluator I) (capacity (PRF.paramsWord p) p.inLen p.keyLen))

theorem prep_run (pw k : Word) (w κ a : ℕ) (hk : k.length=κ) :
    (prep pw w κ).run (toBits w a ++ k) =
      PMF.pure (frame (arg pw k (toBits w a)) ++ (toBits w (a+1) ++ k)) := by
  rw [prep,run_boundedM _ (prep_shape ..).1 (prep_shape ..).2,List.take_of_length_le (by simp [hk])]
  have take : (toBits w a ++ k).take w=toBits w a := by simpa using List.take_left (toBits w a) k
  have drop : (toBits w a ++ k).drop w=k := by simpa using List.drop_left (l₁ := toBits w a) (l₂ := k)
  have len : (frame pw ++ frame k ++ frame (toBits w a)).length ≤ pw.length*2+2*κ+2*w+3 := by simp [hk];omega
  simp only [prepareP,run_seq,run_prim,Prim.apply,
    run_mvL (show (1:Fin 42)≠0 by decide),run_putW,inputStore,
    Function.update_self,Function.update_of_ne,take,drop] 
  have len' : (frame pw ++ (frame k ++ frame (toBits w a))).length ≤ pw.length*2+2*κ+2*w+3 := by simp [hk];omega
  simp [run_frmN (show (5:Fin 42)≠4 by decide),run_frmN (show (5:Fin 42)≠3 by decide),
    run_frmN (show (41:Fin 42)≠5 by decide),run_mvL (show (41:Fin 42)≠2 by decide),
    run_mvL (show (41:Fin 42)≠0 by decide),bump_run w a,hk,len,len',arg,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

  rw [run_frmN (show (41:Fin 42)≠5 by decide) _ _ (by simp [hk]; omega)]
  rw [bump_run w a _ (by simp)]
  simp [← hk,List.append_assoc,List.take_of_length_le (show (toBits w (a+1)).length≤w by simp)]
theorem law (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (a : ℕ) (hk : k.length=p.keyLen) :
    (issue p I).run (toBits p.inLen a ++ k) = (PRF.eval p I k (toBits p.inLen a)).map
      (fun tok => frame tok ++ (toBits p.inLen (a+1) ++ k)) := by
  rw [issue,Machine.run_andThenLin,prep_run _ _ _ _ _ hk,PMF.pure_bind,Carry.run_onFirst _ _ _ _
    (by simp [arg,capacity,hk,encodeTuple_cons,encodeTuple_nil];omega)]
  rw [show (PRFOutputBlocks.Generator.evaluator I).run (arg (PRF.paramsWord p) k (toBits p.inLen a)) = _ from PRFOutputBlocks.Generator.evaluator_run ..]
def wires (pw : Word) (w κ : ℕ) := (GGMHM.KM+6*3^42*65*241)*(w+κ+(prepareP pw w κ).pcount+2)^2
def bound (p : PRF.Params) (e : ℕ) := 500000*wires (PRF.paramsWord p) p.inLen p.keyLen*
    (Carry.onFirstFactor (capacity (PRF.paramsWord p) p.inLen p.keyLen)*RevocationTree.Call.singleCost e)
theorem cost (p : PRF.Params) (I : Impl PRF.sig) : (issue p I).cost ≤ bound p (I.machine PRF.Alg.eval).cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_boundedM_le _ (prep_shape ..).1 _))
    ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (RevocationTree.Call.single_cost _)))
end Foundations.CounterToken
