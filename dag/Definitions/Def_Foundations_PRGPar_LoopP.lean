import Definitions.Def_Foundations_PRGPar_GlueP
import Definitions.Def_Foundations_MerkleDamgard_LoopMachines

/-! # Re-entering the base generator on a queue of parallel seeds
The round invariant counts remaining seeds and bounds the accumulator including
all future outputs. It covers generator execution and the partially uniform hybrid.
-/
set_option linter.deprecated false
namespace Foundations.PRGParP
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PRGPar GlueP
open MerkleDamgard.MDL (stepK stepK_eq bind_eq_pure)
open Iterate (kpow)

variable (p : PRG.Params) (n sb : ℕ) (g : Impl PRG.sig) (f : List Bool → List Bool)

def result (f : List Bool → List Bool) (a : List Bool) (skip : ℕ) (xs : List (List Bool)) :=
  a ++ ((xs.drop skip).map f).flatten

theorem result_cons (a : List Bool) (k : ℕ) (x : List Bool) (xs : List (List Bool)) :
    result f a k (x::xs) = result f (if k=0 then a++f x else a) (k-1) xs := by
  cases k <;> simp [result,List.append_assoc]

structure Good (a : List Bool) (k : ℕ) (xs : List (List Bool)) : Prop where
  rounds : xs.length ≤ n
  skip : k ≤ xs.length
  words : ∀ x ∈ xs, x.length = p.seedLen
  room : a.length + (xs.length-k)*p.outLen ≤ n*p.outLen

theorem good_next (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen)
    {a k x xs} (h : Good p n a k (x::xs)) :
    Good p n (if k=0 then a++f x else a) (k-1) xs := by
  obtain ⟨hr,hk,hw,ha⟩ := h
  simp only [List.length_cons] at hr hk ha
  refine ⟨by omega,by omega,fun u hu => hw u (by simp [hu]),?_⟩
  have hx := hfl x (hw x (by simp))
  cases k <;> simpa [Nat.succ_mul,hx,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha

theorem state_length {a k xs} (h : Good p n a k xs) :
    (state p a k xs.flatten).length ≤ cap p n sb := by
  obtain ⟨hr,hk,hw,ha⟩ := h
  have hl := length_flatten_eq p.seedLen xs hw
  have hm := Nat.mul_le_mul_right p.seedLen hr
  simp only [List.length_flatten] at hl
  simp [state,GGM.length_encodeTuple',cap]; omega

theorem step_cons (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (a : List Bool) (k : ℕ) (x : List Bool) (xs : List (List Bool)) (h : Good p n a k (x::xs)) :
    stepK (g.machine PRG.Alg.gen) (stepMP p n sb) (state p a k (x::xs).flatten) =
      PMF.pure (state p (if k=0 then a++f x else a) (k-1) xs.flatten) := by
  have hx := h.words x (by simp)
  have ht : ((x::xs).flatten).take p.seedLen = x := by simp [← hx]
  have hd : ((x::xs).flatten).drop p.seedLen = xs.flatten := by simp [← hx]
  have hl := length_flatten_eq p.seedLen (x::xs) h.words
  have hb := Nat.mul_le_mul_right p.seedLen h.rounds
  unfold state
  rw [ht,encodeTuple_cons,stepK_eq]
  apply bind_eq_pure
  intro w hw
  rw [out_g p g f hf hfl hL x hx w hw, ← encodeTuple_cons]
  simpa only [hd,state] using run_stepMP p n sb k a (x::xs).flatten (f x)
    (by have := h.room; omega) (by omega) (hfl _ hx) (h.skip.trans h.rounds)

theorem run_loopP (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) (hL : 0 < p.outLen)
    (F : Machine) (a : List Bool) (k : ℕ) (xs : List (List Bool)) (h : Good p n a k xs) :
    (MLoop.loopMachine (g.machine PRG.Alg.gen) (stepMP p n sb) F (cap p n sb) xs.length).run
      (state p a k xs.flatten) = F.run (state p (result f a k xs) 0 []) := by
  let step := stepK (g.machine PRG.Alg.gen) (stepMP p n sb)
  let Inv := fun j w => ∃ a' k' xs', xs'.length = j ∧ Good p n a' k' xs' ∧ w = state p a' k' xs'.flatten
  have round : ∀ j w, Inv (j+1) w → ∃ u r, w = MultiTapeTM.frame u ++ r ∧
      ((g.machine PRG.Alg.gen).run u).bind (fun y => (stepMP p n sb).run (MultiTapeTM.frame y ++ r)) = step w := by
    rintro j _ ⟨a',k',xs',-,_,rfl⟩
    exact ⟨_,_,encodeTuple_cons ..,(stepK_eq ..).symm⟩
  have next : ∀ j w, Inv (j+1) w → ∀ v ∈ (step w).support, Inv j v := by
    rintro j _ ⟨a',k',_ | ⟨x,rs⟩,hj,hg,rfl⟩
    · simp at hj
    · intro v hv
      simp only [step,step_cons p n sb g f hf hfl hL _ _ _ _ hg,PMF.support_pure,Set.mem_singleton_iff] at hv
      exact ⟨_,_,rs,by simpa using hj,good_next p n f hfl hg,hv⟩
  have iter : ∀ (rs : List (List Bool)) (a' : List Bool) (k' : ℕ), Good p n a' k' rs →
      kpow step rs.length (state p a' k' rs.flatten) = PMF.pure (state p (result f a' k' rs) 0 []) := by
    intro rs
    induction rs with
    | nil =>
      intro a' k' hg
      obtain rfl : k' = 0 := by have := hg.skip; simpa using this
      simp [kpow,result]
    | cons x rs ih =>
      intro a' k' hg
      simp only [List.length_cons,kpow,step,step_cons p n sb g f hf hfl hL _ _ _ _ hg,PMF.pure_bind]
      rw [result_cons]; exact ih _ _ (good_next p n f hfl hg)
  rw [MLoop.run_loopMachine step Inv round next _ _ _ ⟨a,k,xs,rfl,h,rfl⟩ (state_length p n sb h),
    iter xs a k h,PMF.pure_bind]

noncomputable def gen (G : Machine) : Machine :=
  (prepMP p n sb).andThenLin (MLoop.loopMachine G (stepMP p n sb) (finMP p n sb false) (cap p n sb) n)

noncomputable def implP (g : Impl PRG.sig) : Impl PRG.sig where
  machine _ := if p.outLen = 0 then wordMP (encodeTuple [[]]) else gen p n sb (g.machine PRG.Alg.gen)
  deterministic _ _ := by
    split_ifs
    · exact deterministic_boundedM _ (coinFree_putW _ _) _
    · exact Carry.deterministic_andThenLin _ _ (PRGSeqP.deterministic_mach (cf_prepQ ..) _)
        (MLoop.deterministic_loopMachine _ _ _ (g.deterministic PRG.Alg.gen rfl)
          (deterministic_mach (cf_stepQ ..) _) (deterministic_mach (cf_finQ ..) _) _ _)

theorem isParallel_implP (hf : Computes p g f)
    (hfl : ∀ x : List Bool, x.length = p.seedLen → (f x).length = p.outLen) :
    IsParallel p n sb f (implP p n sb g) := by
  intro s hs
  unfold PRG.gen
  rw [Glue.out1_eq_map _ _ rfl]
  simp only [implP]
  have hp := length_parF p n f hfl s hs
  by_cases h0 : p.outLen = 0
  · rw [if_pos h0,run_wordMP,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
    congr 1
    exact (List.length_eq_zero_iff.mp (by rw [hp,h0]; simp)).symm
  · let xs := Lamport.chunks p.seedLen n s
    have hl : xs.length = n := length_chunks .. 
    have hg : Good p n [] 0 xs := ⟨hl.le,by omega,chunks_words _ _ _ hs,by simp [hl]⟩
    have hr := run_loopP p n sb g f hf hfl (Nat.pos_of_ne_zero h0) (finMP p n sb false) [] 0 xs hg
    rw [hl,show xs.flatten = s from flatten_chunks _ _ _ hs] at hr
    rw [if_neg h0,gen,Machine.run_andThenLin,run_prepMP p n sb s hs,PMF.pure_bind,hr,
      run_finMP p n sb false _ (by simpa [result,parF,xs] using hp.le),PMF.pure_map]
    simp [result,parF,xs,PRFMAC.dec1_encodeTuple_single]

end Foundations.PRGParP
