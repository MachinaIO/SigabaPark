import Definitions.Def_Foundations_CBC_ChainIOP
import Definitions.Def_Foundations_MerkleDamgard_LoopMachines

/-! # The CBC chain invariant and loop law
A completed block moves from the remaining input to the output while preserving
the bound on their combined length. After the last real block the state is held
fixed for the remaining public rounds.
-/
namespace Foundations.CBCChain
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CBC CBCI
open MerkleDamgard.MDL (stepK stepK_eq)

structure Data where
  prev : List Bool
  todo : List (List Bool)
  acc : List Bool

def Good (n L : ℕ) (d : Data) : Prop :=
  d.prev.length=n ∧ d.todo.length≤L ∧ (∀ z∈d.todo,z.length=n) ∧
    d.acc.length+d.todo.length*n ≤ (L+1)*n

def arg (e : Bool) (x v : List Bool) := if e then OTP.xorWord x v else x

def value (e : Bool) (f : List Bool → List Bool) (prev : List Bool) : List (List Bool) → List Bool
  | [] => []
  | x::xs =>
    let y := f (arg e x prev)
    (if e then y else OTP.xorWord y prev) ++ value e f (if e then y else x) xs

def advance (e : Bool) (f : List Bool → List Bool) (d : Data) : Data :=
  match d.todo with
  | [] => d
  | x::xs =>
    let y := f (arg e x d.prev)
    ⟨if e then y else x,xs,d.acc++(if e then y else OTP.xorWord y d.prev)⟩

def word (e : Bool) (q : BlockCipher.Params) (k : List Bool) (d : Data) :=
  state e q k d.prev d.todo.flatten d.acc

theorem good_next (e : Bool) (n L : ℕ) (f : List Bool → List Bool)
    (hf : ∀ x : List Bool,x.length=n → (f x).length=n) (d : Data) (h : Good n L d) :
    Good n L (advance e f d) := by
  obtain ⟨v,_|⟨x,xs⟩,a⟩ := d
  · exact h
  obtain ⟨hv,hl,hw,ha⟩ := h
  change v.length=n at hv
  change (x::xs).length≤L at hl
  change ∀ z∈x::xs,z.length=n at hw
  change a.length+(x::xs).length*n ≤ (L+1)*n at ha
  have hx := hw x (by simp)
  have hy : (f (arg e x v)).length=n := hf _ (by cases e <;> simp [arg,hx])
  have hw' : ∀ z∈xs,z.length=n := fun z hz => hw z (List.mem_cons_of_mem _ hz)
  simp only [List.length_cons,Nat.succ_mul] at ha hl
  cases e <;> simp only [advance,Good,Bool.false_eq_true,ite_false,ite_true,List.length_append,OTP.length_xorWord] at * <;>
    exact ⟨by assumption,by omega,hw',by rw [Nat.add_mul];omega⟩

theorem preserve (e : Bool) (f : List Bool → List Bool) (d : Data) :
    (advance e f d).acc ++ value e f (advance e f d).prev (advance e f d).todo =
      d.acc ++ value e f d.prev d.todo := by
  obtain ⟨v,_|⟨x,xs⟩,a⟩ := d <;> simp [advance,value,List.append_assoc]

theorem round_step (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ)
    (k : List Bool) (hk : k.length=q.keyLen) (hn : 0<q.blockLen) (G : Machine)
    (f : List Bool → List Bool) (hf : ∀ x : List Bool,x.length=q.blockLen →
      G.run (encodeTuple [pwB q,k,x]) = PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen)
    (d : Data) (hd : Good q.blockLen L d) :
    stepK G (stepM e p q L) (word e q k d) = PMF.pure (word e q k (advance e f d)) := by
  obtain ⟨v,xs,a⟩ := d
  obtain ⟨hv,hl,hw,ha⟩ := hd
  change v.length=_ at hv
  change xs.length≤_ at hl
  change ∀ z∈xs,z.length=_ at hw
  change a.length+xs.length*q.blockLen≤_ at ha
  have hsz : xs.flatten.length ≤ L*q.blockLen := by
    rw [length_flatten_of _ _ hw];exact Nat.mul_le_mul_right _ hl
  cases xs with
  | nil =>
    simp only [word,state,List.flatten_nil,query,ite_true]
    rw [encodeTuple_cons,stepK_eq]
    rw [hf v hv |>.1,PMF.pure_bind,← encodeTuple_cons]
    rw [step_run e p q L k v [] a _ hk hv (hf _ hv).2 (by simp) (by simpa using ha)]
    simp [advance,word,state,query]
  | cons x xs =>
    have hx := hw x (by simp)
    have hx' : x++xs.flatten ≠ [] := by intro h;have := congrArg List.length h;simp [hx] at this;omega
    have hq : query e q.blockLen v (x++xs.flatten) = arg e x v := by simp [query,hx',arg,List.take_left' hx]
    have ht : (arg e x v).length=q.blockLen := by cases e <;> simp [arg,hx]
    simp only [word,state,List.flatten_cons,hq]
    rw [encodeTuple_cons,stepK_eq]
    rw [(hf _ ht).1,PMF.pure_bind,← encodeTuple_cons]
    rw [step_run e p q L k v (x++xs.flatten) a _ hk hv (hf _ ht).2 hsz (by
      rw [if_neg hx'];simp only [List.length_cons,Nat.succ_mul] at ha; rw [Nat.add_mul]; omega)]
    simp [state,word,advance,hx',List.take_left' hx,List.drop_left' hx]

noncomputable def loop (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L t : ℕ) (G : Machine) :=
  MLoop.loopMachine G (stepM e p q L) (finM p q L) (cap p q L) t

theorem loop_run (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L t : ℕ) (k : List Bool)
    (hk : k.length=q.keyLen) (G : Machine) (f : List Bool → List Bool)
    (hf : 0<q.blockLen → ∀ x : List Bool,x.length=q.blockLen →
      G.run (encodeTuple [pwB q,k,x]) = PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen)
    (hn : 0<t → 0<q.blockLen) (d : Data) (hd : Good q.blockLen L d) (ht : d.todo.length≤t) :
    (loop e p q L t G).run (word e q k d) =
      PMF.pure (encodeTuple [d.acc++value e f d.prev d.todo]) := by
  let S := stepK G (stepM e p q L)
  let Inv := fun j z => j≤t ∧ ∃ d' : Data,Good q.blockLen L d' ∧ z=word e q k d'
  have Hround : ∀ j z, Inv (j+1) z → ∃ u rest,z=MultiTapeTM.frame u++rest ∧
      (G.run u).bind (fun y => (stepM e p q L).run (MultiTapeTM.frame y++rest))=S z := by
    rintro j _ ⟨_,d',_,rfl⟩
    exact ⟨_,_,encodeTuple_cons ..,(stepK_eq ..).symm⟩
  have Hnext : ∀ j z,Inv (j+1) z → ∀ y ∈ (S z).support,Inv j y := by
    rintro j _ ⟨hj,d',hg,rfl⟩ y hy
    have hn' := hn (by omega)
    rw [show S _ = _ from round_step e p q L k hk hn' G f (hf hn') d' hg,PMF.mem_support_pure_iff] at hy
    exact ⟨by omega,_,good_next e _ _ f (fun x hx => (hf hn' x hx).2) d' hg,hy⟩
  have hh : (word e q k d).length ≤ cap p q L := state_len e p q L _ _ _ _ hk hd.1
    (by rw [length_flatten_of _ _ hd.2.2.1]; exact Nat.mul_le_mul_right _ hd.2.1)
    (by have := hd.2.2.2;omega)
  rw [loop,MLoop.run_loopMachine S Inv Hround Hnext _ _ _ ⟨le_rfl,d,hd,rfl⟩ hh]
  have go : ∀ j, j≤t → ∀ d' : Data,Good q.blockLen L d' → d'.todo.length≤j →
      (Iterate.kpow S j (word e q k d')).bind (finM p q L).run =
        PMF.pure (encodeTuple [d'.acc++value e f d'.prev d'.todo]) := by
    intro j;induction j with
    | zero =>
      rintro _ ⟨v,xs,a⟩ hg hj
      obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by exact Nat.eq_zero_of_le_zero hj)
      simp only [Iterate.kpow,PMF.pure_bind,word,List.flatten_nil,value,List.append_nil]
      exact fin_run e p q L _ _ _ hk hg.1 (by simpa using hg.2.2.2)
    | succ j ih =>
      intro hj d' hg ht'
      have hn' := hn (by omega)
      have hs := round_step e p q L k hk hn' G f (hf hn') d' hg
      change (((S (word e q k d')).bind _).bind _)=_
      rw [show S _ = _ from hs,PMF.pure_bind,ih (by omega) _ (good_next e _ _ f (fun x hx => (hf hn' x hx).2) d' hg) (by
        obtain ⟨v,_|⟨x,xs⟩,a⟩ := d' <;> simpa [advance] using ht' <;> omega),preserve]
  exact go t le_rfl d hd ht

end Foundations.CBCChain
