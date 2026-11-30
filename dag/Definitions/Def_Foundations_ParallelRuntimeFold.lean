import Definitions.Def_Foundations_ParallelRuntimeStages

/-! The same native loop processes every runtime message with up to L indexed blocks. -/
namespace Foundations.ParallelRuntimeFold
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open PrefixCBCExpansion (Block)
open HashComposeMachineView (W)
open ParallelRuntimeStages (state next first finish pop_run flags advance)
def step {n : ℕ} (h : W → Block n) (a : Block n) (xs : List W) : Block n :=
  match xs with
  | [] => a
  | x::_ => a+h x

theorem round {n : ℕ} (d C : ℕ) (hd : 0<d) (a : Block n) (xs : List W) (v : Block n)
    (width : ∀ x∈xs,x.length=d) (fit : xs.flatten.length≤C) (hn : n≤C) (pos : 0<C) :
    (next d C).run (encodeTuple [PRF.funWord v,[!xs.isEmpty],PRF.funWord a,xs.tail.flatten]) =
      PMF.pure (state (if xs.isEmpty then a else a+v) xs.tail) := by
  have hl : xs.tail.flatten.length≤C := by cases xs <;> simp_all <;> omega
  have sum : (xs.map List.length).tail.sum≤C := by simpa using hl
  have hw : ∀ x∈xs.tail,x.length=d := fun x hx => width x (List.mem_of_mem_tail hx)
  rw [next,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> simp [PRF.funWord_length] <;> omega)
    (by simp [GGM.length_encodeTuple',PRF.funWord_length];omega)]
  apply congrArg PMF.pure
  simp only [advance,run_seq,run_ifBit]
  cases xs <;> simp [ld,updApp,hd,run_nop,run_prim,Prim.apply,SigabaNeo.Tape.hd] <;>
    apply pop_run _ _ hd _ _ _ _ _ _ _ _ hw hl hn pos <;> simp [ld,updApp,Prim.apply,IndexedParityTape.xor]
  exact IndexedParityTape.xor n a v

def cap (d n L : ℕ) := d*L+n+1
noncomputable def loop (d n L : ℕ) (M : Machine) :=
  let C := cap d n L
  MLoop.loopMachine M (next d C) (finish C) (8*C+12) L
noncomputable def machine (d n L : ℕ) (M : Machine) :=
  (first (n:=n) d (cap d n L)).andThenLin (loop d n L M)

theorem fold {n : ℕ} (d L : ℕ) (hd : 0<d) (M : Machine) (h : W → Block n)
    (eval : ∀ x,M.run x=PMF.pure (PRF.funWord (h x))) (xs : List W)
    (width : ∀ x∈xs,x.length=d) (limit : xs.length≤L) :
    (machine d n L M).run xs.flatten=PMF.pure (PRF.funWord ((xs.map h).sum)) := by
  let C := cap d n L
  have hn : n≤C := by unfold C cap;omega
  have hp : 0<C := by unfold C cap;omega
  have fit (ys : List W) (hw : ∀ y∈ys,y.length=d) (hl : ys.length≤L) : ys.flatten.length≤C := by
    rw [CBC.length_flatten_of d ys hw]
    exact (Nat.mul_le_mul_right d hl).trans (by unfold C cap;rw [Nat.mul_comm];omega)
  let S := MerkleDamgard.MDL.stepK M (next d C)
  let Inv := fun j z => ∃ (a : Block n) (ys : List W),z=state a ys ∧ ys.length≤j ∧ ys.length≤L ∧ ∀ y∈ys,y.length=d
  have one (a : Block n) (ys : List W) (hl : ys.length≤L) (hw : ∀ y∈ys,y.length=d) :
      S (state a ys)=PMF.pure (state (step h a ys) ys.tail) := by
    rw [show S (state a ys)=_ from MerkleDamgard.MDL.stepK_eq M (next d C) _ _,eval,PMF.pure_bind]
    have r := round d C hd a ys (h (ys.headD [])) hw (fit ys hw hl) hn hp
    cases ys <;> exact r
  have hr : ∀ j z,Inv (j+1) z → ∃ u rest,z=MultiTapeTM.frame u++rest ∧
      (M.run u).bind (fun v => (next d C).run (MultiTapeTM.frame v++rest))=S z := by
    rintro j _ ⟨a,ys,rfl,-,-,-⟩
    exact ⟨_,_,encodeTuple_cons ..,(MerkleDamgard.MDL.stepK_eq ..).symm⟩
  have hs : ∀ j z,Inv (j+1) z → ∀ y∈(S z).support,Inv j y := by
    rintro j _ ⟨a,ys,rfl,hj,hl,hw⟩ y hy
    rw [one a ys hl hw,PMF.mem_support_pure_iff] at hy
    refine ⟨_,ys.tail,hy,?_,by cases ys <;> simp_all <;> omega,fun x hx => hw x (List.mem_of_mem_tail hx)⟩
    cases ys <;> simp_all
  have go (j : ℕ) (a : Block n) (ys : List W) (hj : ys.length≤j) (hl : ys.length≤L) (hw : ∀ y∈ys,y.length=d) :
      (Iterate.kpow S j (state a ys)).bind (finish C).run=PMF.pure (PRF.funWord (a+(ys.map h).sum)) := by
    induction j generalizing a ys with
    | zero =>
      obtain rfl : ys=[] := List.length_eq_zero_iff.mp (by omega)
      simp only [Iterate.kpow,PMF.pure_bind,List.map_nil,List.sum_nil,add_zero]
      exact ParallelRuntimeStages.last C a hn
    | succ j ih =>
      change ((S (state a ys)).bind _).bind _=_
      rw [one a ys hl hw,PMF.pure_bind]
      cases ys with
      | nil => exact ih a [] (by simp) (by simp) (by simp)
      | cons x ys =>
        simp only [List.tail_cons,step] at *
        rw [ih _ ys (by simpa using hj) (by simp at hl;omega) (fun y hy => hw y (List.mem_cons_of_mem _ hy))]
        simp [step,add_assoc]
  have size : (state (0:Block n) xs).length≤8*C+12 := by
    have len := fit xs width limit
    cases xs <;> simp_all [state,GGM.length_encodeTuple',PRF.funWord_length] <;> omega
  rw [machine,Machine.run_andThenLin,ParallelRuntimeStages.initial d C hd xs width (fit xs width limit) hn hp,PMF.pure_bind,
    loop,MLoop.run_loopMachine S Inv hr hs _ _ _ ⟨0,xs,rfl,limit,limit,width⟩ size,go L 0 xs limit limit width,zero_add]

end Foundations.ParallelRuntimeFold
