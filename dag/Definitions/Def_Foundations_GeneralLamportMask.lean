import Definitions.Def_Foundations_LamportSelect
import Definitions.Def_Foundations_GeneralLamportGame

/-! Boneh–Shoup §14.2.1. A costed encoder returns a characteristic word.
The selector copies exactly the indicated frames in increasing index order.
The same machine selects secret entries for signing and public targets for verification. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM

def mask {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ S))

structure Encoding (p : Signature.Params) (n : ℕ)
    (P : List Bool → Finset (Fin n)) (E : Machine) : Prop where
  deterministic : E.Deterministic
  run : ∀ m, Signature.IsMsg p m → E.run m = PMF.pure (mask (P m))
  nonempty : ∀ m, Signature.IsMsg p m → (P m).Nonempty
  free : ∀ m m', Signature.IsMsg p m → Signature.IsMsg p m' → m ≠ m' → ¬ P m ⊆ P m'

def select {α : Type} : List Bool → List α → List α
  | b :: bs, x :: xs => if b then x :: select bs xs else select bs xs
  | _, _ => []

theorem selected_width (bs : List Bool) (xs : List (List Bool)) (w : ℕ)
    (hw : ∀ x ∈ xs, x.length=w) :
    (encodeTuple (select bs xs)).length ≤ xs.length*(2*w+1) := by
  induction bs generalizing xs with
  | nil => simp [select,encodeTuple_nil]
  | cons b bs ih =>
    cases xs with
    | nil => simp [select,encodeTuple_nil]
    | cons x xs =>
      have hx := hw x (by simp)
      have h := ih xs (fun z hz => hw z (by simp [hz]))
      rw [two_mul] at h
      cases b <;> simp [select,encodeTuple_cons,length_frame,hx,Nat.succ_mul] <;> omega

def step (w : ℕ) : Prog 42 :=
  (.ifBit 2 (mvL 8 1 w) (dropL 1 w)) ⨾ .prim (.tail 2)

def steps (w n : ℕ) := rep 8 (step (2*w+1)) n

theorem lf_step (w : ℕ) : (step w).LoopFree := ⟨⟨lf_mvL ..,lf_dropL ..⟩,trivial⟩
theorem cf_step (w : ℕ) : (step w).CoinFree := by
  have a := cf_mvL (8 : Fin 42) 1 w
  have b := cf_dropL (1 : Fin 42) w
  simp [step,CoinFree,coinFreeB] at a b ⊢
  simp [a,b]

theorem run_step (w : ℕ) (b : Bool) (bs a rest : List Bool) (s : Store 42)
    (ha : a.length=w) (hk : s 1=a++rest) (hm : s 2=b::bs) :
    run (step w) s = Function.update (Function.update (Function.update s 8
      (s 8 ++ if b then a else [])) 1 rest) 2 bs := by
  have ht : (a++rest).take w=a := by simp [← ha]
  have hd' : (a++rest).drop w=rest := by simp [← ha]
  cases b <;> simp [step,run_seq,run_ifBit,hd,hm,run_mvL (by decide : (8 : Fin 42) ≠ 1),
    run_dropL,run_prim,Prim.apply,hk,ht,hd',Function.update_eq_self]

theorem run_steps (w : ℕ) (bs : List Bool) (xs : List (List Bool)) (s : Store 42)
    (hl : xs.length=bs.length) (hw : ∀ x∈xs,x.length=w)
    (hk : s 1=encodeTuple xs) (hm : s 2=bs) :
    run (steps w bs.length) s =
      Function.update (Function.update (Function.update s 8 (s 8++encodeTuple (select bs xs))) 1 []) 2 [] := by
  induction bs generalizing xs s with
  | nil =>
    have h := List.length_eq_zero_iff.mp hl
    subst xs
    simp only [steps,List.length_nil,rep,run_nop]
    funext j
    simp [select,encodeTuple_nil,Function.update_apply] at *
    split_ifs <;> simp_all
  | cons b bs ih =>
    obtain _ | ⟨x,xs⟩ := xs
    · simp at hl
    have hr := run_step (2*w+1) b bs (MultiTapeTM.frame x) (encodeTuple xs) s
      (by rw [length_frame,hw x (by simp)]) (by simpa [encodeTuple_cons] using hk) hm
    simp only [steps,List.length_cons,rep,run_seq]
    rw [hr,show rep 8 (step (2*w+1)) bs.length=steps w bs.length by rfl,
      ih xs _ (by simpa using hl) (fun z hz => hw z (by simp [hz])) (by simp) (by simp)]
    funext j
    cases b <;> simp [select,encodeTuple_cons,Function.update_apply,List.append_assoc] <;> split_ifs <;> rfl

def core (w n : ℕ) : Prog 42 := steps w n ⨾ frmN 41 8 (n*(2*w+1))
def cap (w n : ℕ) := 2*n+2*(n*(2*w+1))+2
noncomputable def selector (w n : ℕ) : Machine := parseM [2,1] (core w n) (cap w n+1) (cap w n)

theorem lf_core (w n : ℕ) : (core w n).LoopFree := ⟨lf_rep _ (lf_step _) _,lf_frmN ..⟩
theorem cf_core (w n : ℕ) : (core w n).CoinFree := by
  have a := cf_rep (8 : Fin 42) (cf_step (2*w+1)) n
  have b := cf_frmN (41 : Fin 42) 8 (n*(2*w+1))
  simpa [core,steps,CoinFree,coinFreeB] using And.intro a b

theorem selector_run (w n : ℕ) (bs : List Bool) (xs : List (List Bool))
    (hb : bs.length=n) (hl : xs.length=n) (hw : ∀ x∈xs,x.length=w) :
    (selector w n).run (encodeTuple [bs,encodeTuple xs]) =
      PMF.pure (encodeTuple [encodeTuple (select bs xs)]) := by
  have lx := Glue.length_encodeTuple_eq xs w hw
  rw [hl] at lx
  rw [selector,run_parseM _ (by unfold Reserved;decide) _ (lf_core ..) (cf_core ..) _ _ _ rfl
    (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl <;> unfold cap <;> omega)
    (by rw [PRFMAC.length_two,lx,hb,cap])]
  let s := ld ([2,1] : List (Fin 42)) [bs,encodeTuple xs]
  have hr := run_steps w bs xs s (hl.trans hb.symm) hw (by simp [s,ld,updApp]) (by simp [s,ld,updApp])
  rw [hb] at hr
  change PMF.pure (run (core w n) s 41) = _
  rw [core,run_seq,hr,run_frmN (by decide : (41 : Fin 42) ≠ 8) _ _ (by
    simpa [s,ld,updApp,hl] using selected_width bs xs w hw)]
  simp [s,ld,updApp,encodeTuple_single]

def selectorCost (w n : ℕ) := GGMHM.KM *
  (cap w n + 2*(8*(cap w n+1)+2) + (n*pcount (step (2*w+1))+1+(5*(n*(2*w+1))+2))+2)^2

theorem selector_cost (w n : ℕ) : (selector w n).cost ≤ selectorCost w n := by
  apply (cost_parseM_le [2,1] (lf_core w n) (cap w n+1) (cap w n)).trans
  simp [selectorCost,core,steps,pcount,pcount_rep,pcount_frmN]

end Foundations.GeneralLamport.Native
