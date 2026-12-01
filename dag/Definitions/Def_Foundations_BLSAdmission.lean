import Definitions.Def_Foundations_BLSRecognition
import Definitions.Def_Foundations_BLSVerifyMachine
import Definitions.Def_Foundations_Cascade_PacketChain

/-! # Compiled admission for arbitrary BLS message and subgroup encodings

The fallback word can carry the old private state. Rejection selects this
word, so the table and signing budget are preserved. -/
namespace Foundations.BLSAdmission
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter MerkleBounds
open BLSRecognition

def dispatch (N : ℕ) := tuple [field N 3,field N 1,field N 2]
def selectOut (N : ℕ) := blank 2 (field N 3) (field N 1)

theorem dispatch_run (N : ℕ) (b no yes : Word) (hl : (encodeTuple [b,no,yes]).length≤N) :
    (route N [1,2,3] (dispatch N)).M.run (encodeTuple [b,no,yes]) =
      PMF.pure (encodeTuple [yes,b,no]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hl]
  have h (v : Word) (hv : v∈[b,no,yes]) := (field_len _ _ hv).trans hl
  simp (config:={decide:=true}) [dispatch,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (h b (by simp)),List.take_of_length_le (h no (by simp)),List.take_of_length_le (h yes (by simp))]

theorem select_run (N : ℕ) (v b no : Word) (hl : (encodeTuple [v,b,no]).length≤N) :
    (route N [1,2,3] (selectOut N)).M.run (encodeTuple [v,b,no]) = PMF.pure (if b=[] then no else v) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hl]
  have h (w : Word) (hw : w∈[v,b,no]) := (field_len _ _ hw).trans hl
  by_cases hb : b=[] <;> simp (config:={decide:=true}) [selectOut,blank,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,hb,List.take_of_length_le (h no (by simp)),List.take_of_length_le (h v (by simp))]

noncomputable def stage {S : Word → Prop} (R : Recognizer S) (N : ℕ) (a : Stage) :=
  chain (first N (BLSVerifyMachine.evaluator R.machine)) fun B =>
    carry (route B [1,2,3] (dispatch B)) (fun _ => a) (fun C => route C [1,2,3] (selectOut C))

open Classical in
theorem law {S : Word → Prop} (R : Recognizer S) (N : ℕ) (a : Stage) (w no yes : Word)
    (hl : (encodeTuple [w,no,yes]).length≤N) : (stage R N a).M.run (encodeTuple [w,no,yes]) =
      if S w then a.M.run yes else PMF.pure no := by
  let b := answer (decide (S w))
  unfold stage
  apply pure_chain _ _ _ (encodeTuple [b,no,yes])
  · rw [first_run _ _ _ _ hl]
    change (R.machine.run w).map _ = _
    rw [R.law,PMF.pure_map]
  intro h
  trans (a.M.run yes).bind fun v => PMF.pure (if b=[] then no else v)
  · apply carry_run _ _ _ _ yes _ (dispatch_run _ _ _ _ h) (a.M.run yes) id
    · intro _; rw [PMF.map_id]
    · intro v _ hv; exact select_run _ v b no hv
  · by_cases ok : S w <;> simp [b,answer,ok]

theorem cost : ∃ K d : ℕ, ∀ (S : Word → Prop) (R : Recognizer S) (N : ℕ) (a : Stage),
    (stage R N a).M.cost ≤ K*(R.machine.cost+N+a.bound+1)^d := by
  let base := fun i : ℕ × ℕ × ℕ => i.1+i.2.1+i.2.2
  let X := fun i : ℕ × ℕ × ℕ => i.1
  let Y := fun i : ℕ × ℕ × ℕ => i.2.1
  let Z := fun i : ℕ × ℕ × ℕ => i.2.2
  have hx : Poly base X := linear (by intro i; dsimp [base,X];omega)
  have hy : Poly base Y := linear (by intro i; dsimp [base,Y];omega)
  have hz : Poly base Z := linear (by intro i; dsimp [base,Z];omega)
  let firstB := fun x y : ℕ => (4*x+15921400)*y
  let disp := fun n => (route n [1,2,3] (dispatch n)).bound
  let sel := fun n => (route n [1,2,3] (selectOut n)).bound
  have fi {f g : ℕ × ℕ × ℕ → ℕ} (hf : Poly base f) (hg : Poly base g) :
      Poly base (fun i => firstB (f i) (g i)) := (((MerkleBounds.const 4).mul hf).add (MerkleBounds.const _)).mul hg
  have rout {f : ℕ × ℕ × ℕ → ℕ} (hf : Poly base f) :
      Poly base (fun i => disp (f i)) ∧ Poly base (fun i => sel (f i)) := by
    constructor <;> simp only [disp,sel,route,dispatch,selectOut,blank,field,slice,tuple,cat,framed,lit,
      List.length_cons,List.length_nil]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have e := fi hy hx
  have f := (rout e).1
  have g := fi f hz
  have j := (rout g).2
  have endB := ((MerkleBounds.const 500000).mul e).mul (((MerkleBounds.const 500000).mul f).mul
    (((MerkleBounds.const 500000).mul g).mul j))
  obtain ⟨K,d,h⟩ := endB
  exact ⟨K,d,fun S R N a => (Stage.cost _).trans (h (R.machine.cost,N,a.bound))⟩

theorem subgroup (P : Certified.Params) (R : Subgroup P) (N : ℕ) (a : Stage) (w no yes : Word)
    (hl : (encodeTuple [w,no,yes]).length≤N) : (stage R N a).M.run (encodeTuple [w,no,yes]) =
      if (BLSAggregateROM.readKey P w).isSome then a.M.run yes else PMF.pure no := by
  classical
  rw [law R N a w no yes hl]
  by_cases h : w∈BLSAggregateROM.keys P <;> simp [BLSAggregateROM.readKey,h]

end Foundations.BLSAdmission
