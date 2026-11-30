import Definitions.Def_Foundations_Impl_GenericThresholdSig_KeyLoop

/-! # Apply one base machine independently to every framed input

The state has the pending inputs followed by the outputs already obtained.
After the base machine consumes the first input, bounded tape glue moves the
new output to the far end. Thus the final list is in the same order as the
input list. This loop serves verification of signature shares and encryption
of separately addressed plaintext shares.
-/
namespace Foundations.GenericThresholdSig.MapTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP

def moveP (T : ℕ) : Prog 42 := rdN 4 0 39 (T+1) ⨾ .prim (.copy 41 0) ⨾ frmN 41 4 T

theorem shape (T : ℕ) : (moveP T).LoopFree ∧ (moveP T).CoinFree :=
  ⟨⟨lf_rdN ..,trivial,lf_frmN ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_rdN ..) (SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmN ..))⟩

noncomputable def moveM (T N : ℕ) := boundedM (moveP T) N

theorem move_run (T N : ℕ) (w rest : Word) (ht : w.length ≤ T)
    (hn : (MultiTapeTM.frame w ++ rest).length ≤ N) :
    (moveM T N).run (MultiTapeTM.frame w ++ rest) = PMF.pure (rest ++ MultiTapeTM.frame w) := by
  rw [moveM,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (hn.trans (by omega))]
  rw [moveP,run_seq,run_rdN (by decide) (by decide) (by decide) w rest _ _
    (by simp [inputStore]) (by simp [inputStore]) (by omega),run_seq,run_prim,run_frmN (by decide) _ _
      (by simpa [Prim.apply,inputStore] using ht)]
  simp [Prim.apply,inputStore]

theorem move_cost (T N : ℕ) :
    (moveM T N).cost ≤ (KM + 6*3^42*65*241)*(N+20*(T+1))^2 := by
  apply (cost_boundedM_le _ (shape ..).1 N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [moveP,pcount,pcount_rdN,pcount_frmN]; omega

def budget (M : Machine) (L n : ℕ) := L+n*(2*M.time+1)

noncomputable def applyAll (M Q : Machine) (L n : ℕ) :=
  MLoop.loopMachine M (moveM M.time (budget M L n)) Q L n

/-- Read the first pending job and move its result behind the other frames. -/
noncomputable def kernel (M : Machine) (z : Word) : PMF Word :=
  (M.run (MultiTapeTM.unframe z)).map (fun w => MultiTapeTM.dropFrame z ++ MultiTapeTM.frame w)

theorem kernel_cons (M : Machine) (x : Word) (xs : List Word) :
    kernel M (encodeTuple (x::xs)) = (M.run x).map (fun w => encodeTuple (xs ++ [w])) := by
  simp [kernel,encodeTuple_cons,encodeTuple_append',encodeTuple_nil]

theorem rounds (M : Machine) (xs ys : List Word) :
    Iterate.kpow (kernel M) xs.length (encodeTuple (xs++ys)) =
      (Threshold.seqPMF (xs.map M.run)).map (fun ws => encodeTuple (ys++ws)) := by
  induction xs generalizing ys with
  | nil => simp [Iterate.kpow,Threshold.seqPMF,PMF.pure_map]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,Iterate.kpow,kernel_cons,PMF.bind_map,
      List.append_assoc,Function.comp_apply,ih,List.map_cons,Threshold.seqPMF,List.foldr_cons,
      PMF.map_bind,PMF.map_comp]
    congr 1
    funext w
    simp [Function.comp_def,List.append_assoc,ih,Threshold.seqPMF]

theorem applyAll_run (M Q : Machine) (xs : List Word) (L : ℕ) (hx : (encodeTuple xs).length ≤ L) :
    (applyAll M Q L xs.length).run (encodeTuple xs) =
      (Threshold.seqPMF (xs.map M.run)).bind (fun ws => Q.run (encodeTuple ws)) := by
  let N := budget M L xs.length
  let T := 2*M.time+1
  let Inv := fun (j : ℕ) (z : Word) => ∃ zs : List Word, z = encodeTuple zs ∧
    j ≤ zs.length ∧ z.length + j*T ≤ N
  have hr : ∀ j z, Inv (j+1) z → ∃ u rest, z = MultiTapeTM.frame u ++ rest ∧
      ((M.run u).bind fun w => (moveM M.time N).run (MultiTapeTM.frame w ++ rest)) = kernel M z := by
    intro j z hz
    obtain ⟨zs,rfl,hj,hb⟩ := hz
    cases zs with
    | nil => simp at hj
    | cons u us =>
      refine ⟨u,encodeTuple us,encodeTuple_cons ..,?_⟩
      rw [kernel_cons,← PMF.bind_pure_comp]
      apply Cslib.Probability.PMF.bind_congr_on_support
      intro w hw
      have ht := MLoop.length_le_time_of_mem_run M u w hw
      rw [move_run _ _ _ _ ht (by
        simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,Nat.succ_mul j] at hb ⊢
        dsimp [T] at hb; omega)]
      simp [Function.comp_def,encodeTuple_append',encodeTuple_single]
  have hi : ∀ j z, Inv (j+1) z → ∀ y ∈ (kernel M z).support, Inv j y := by
    intro j z hz
    obtain ⟨zs,rfl,hj,hb⟩ := hz
    cases zs with
    | nil => simp at hj
    | cons u us =>
      intro y hy
      rw [kernel_cons,PMF.mem_support_map_iff] at hy
      obtain ⟨w,hw,rfl⟩ := hy
      refine ⟨_,rfl,by simp at hj ⊢; omega,?_⟩
      have ht := MLoop.length_le_time_of_mem_run M u w hw
      simp only [encodeTuple_append',encodeTuple_single,encodeTuple_cons,List.length_append,
        MultiTapeTM.length_frame,Nat.succ_mul j,encodeTuple_nil,List.length_nil] at hb ⊢
      dsimp [T] at hb ⊢; omega
  rw [applyAll,MLoop.run_loopMachine (kernel M) Inv hr hi _ _ _ ⟨xs,rfl,le_rfl,by dsimp [N,T,budget]; omega⟩ hx]
  have e := rounds M xs []
  simpa [PMF.bind_map,Function.comp_def] using congrArg (fun μ : PMF Word => μ.bind Q.run) e

end Foundations.GenericThresholdSig.MapTape
