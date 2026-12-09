import Definitions.Def_Foundations_Impl_GenericThresholdSig
import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_Impl_GGM_HMain

/-! # Independent key-generator invocations for both generic threshold schemes

A single copy of the base machine runs on the fixed key generator input in each
iteration. The output processor receives that fixed input frame followed by all
raw outputs framed in reverse sampling order. Its choice accommodates both the
ordinary signature key packing and the indexed decryption server keys.
-/
namespace Foundations.GenericThresholdSig.KeyLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM

def putPrefix (u : Word) (B : ℕ) : Prog 42 := putW 41 u ⨾ mvL 41 0 B

theorem lf (u : Word) (B : ℕ) : (putPrefix u B).LoopFree :=
  ⟨loopFree_putW _ _, lf_mvL _ _ _⟩

theorem cf (u : Word) (B : ℕ) : (putPrefix u B).CoinFree := by
  have h := coinFree_putW (41 : Fin 42) u
  have g := cf_mvL (41 : Fin 42) 0 B
  simp only [Prog.CoinFree] at *
  simp [putPrefix,Prog.coinFreeB, *]

noncomputable def prepend (u : Word) (B : ℕ) := boundedM (putPrefix u B) B

theorem run_prepend (u : Word) (B : ℕ) (x : Word) (hx : x.length ≤ B) :
    (prepend u B).run x = PMF.pure (u ++ x) := by
  rw [prepend,run_boundedM _ (lf ..) (cf ..)]
  simp [putPrefix,run_seq,run_mvL (by decide : (41 : Fin 42) ≠ 0),run_putW,
    inputStore, List.take_of_length_le hx,List.take_of_length_le (by omega : x.length ≤ B+1)]

def capacity (M : Machine) (n : ℕ) := n * (2*M.time+1)

noncomputable def batch (M Q : Machine) (x : Word) (n : ℕ) :=
  let u := MultiTapeTM.frame x
  (wordMP u).andThenLin (MLoop.loopMachine M (prepend u (capacity M n)) Q u.length n)

noncomputable def step (M : Machine) (x z : Word) :=
  let u := MultiTapeTM.frame x
  (M.run x).map fun w => u ++ MultiTapeTM.frame w ++ z.drop u.length

theorem rounds (M : Machine) (x : Word) (n : ℕ) (rest : Word) :
    Iterate.kpow (step M x) n (MultiTapeTM.frame x ++ rest) =
      (Threshold.seqPMF (List.replicate n (M.run x))).map
        (fun ws => MultiTapeTM.frame x ++ encodeTuple ws.reverse ++ rest) := by
  induction n generalizing rest with
  | zero => simp [Iterate.kpow,Threshold.seqPMF,PMF.pure_map,encodeTuple_nil]
  | succ n ih =>
    rw [Iterate.kpow, List.replicate_succ]
    dsimp only
    rw [show step M x (MultiTapeTM.frame x ++ rest) = (M.run x).map
      (fun w => MultiTapeTM.frame x ++ (MultiTapeTM.frame w ++ rest)) by simp [step,List.append_assoc]]
    simp only [PMF.bind_map, Function.comp_apply, ih,
      Threshold.seqPMF,List.foldr_cons,PMF.map_bind,PMF.map_comp]
    congr 1
    funext w
    dsimp only [Function.comp_apply]
    rw [ih]
    congr 1
    funext ws
    simp [Function.comp_def,encodeTuple_append',List.append_assoc,encodeTuple_cons,encodeTuple_nil]

theorem batch_run (M Q : Machine) (x input : Word) (n : ℕ) :
    (batch M Q x n).run input = (Threshold.seqPMF (List.replicate n (M.run x))).bind
      (fun ws => Q.run (MultiTapeTM.frame x ++ encodeTuple ws.reverse)) := by
  let u := MultiTapeTM.frame x
  let T := 2*M.time+1
  let Inv := fun j (z : Word) => ∃ r : Word, z = u ++ r ∧ r.length+j*T ≤ n*T
  have hstep (r : Word) : step M x (u ++ r) = (M.run x).map
      (fun w => u ++ (MultiTapeTM.frame w ++ r)) := by simp [step,u, List.append_assoc]
  have lens (w : Word) (hw : w ∈ (M.run x).support) : (MultiTapeTM.frame w).length ≤ T := by
    have h := MLoop.length_le_time_of_mem_run M x w hw
    simp [T,length_frame]; omega
  have hr : ∀ j z, Inv (j+1) z → ∃ v r, z = MultiTapeTM.frame v ++ r ∧
      ((M.run v).bind fun w => (prepend u (capacity M n)).run (MultiTapeTM.frame w ++ r)) = step M x z := by
    intro j z hz
    obtain ⟨r,he,h⟩ := hz
    subst z
    refine ⟨x,r,rfl,?_⟩
    rw [hstep,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro w hw
    apply run_prepend
    have h' := lens w hw
    rw [Nat.succ_mul] at h
    change _ ≤ n*T
    simp only [List.length_append]; omega
  have hi : ∀ j z, Inv (j+1) z → ∀ y ∈ (step M x z).support, Inv j y := by
    intro j z hz
    obtain ⟨r,he,h⟩ := hz
    subst z
    intro y hy
    rw [hstep,PMF.mem_support_map_iff] at hy
    obtain ⟨w,hw,rfl⟩ := hy
    refine ⟨_,rfl,?_⟩
    have h' := lens w hw
    rw [Nat.succ_mul] at h
    simp only [List.length_append]; omega
  rw [batch,Machine.run_andThenLin,run_wordMP,PMF.pure_bind]
  rw [MLoop.run_loopMachine (step M x) Inv hr hi _ n _ ⟨[],by simp [u],by simp⟩ le_rfl]
  have h := rounds M x n []
  simpa [PMF.bind_map,Function.comp_def] using congrArg (fun μ : PMF Word => μ.bind Q.run) h

theorem batch_cost (M Q : Machine) (x : Word) (n : ℕ) :
    (batch M Q x n).cost ≤
      500000 * ((KM + 6*3^42*65*241) * ((MultiTapeTM.frame x).length+3)^2) *
        (KL * ((MultiTapeTM.frame x).length + n +
          (KM + 6*3^42*65*241) * ((MultiTapeTM.frame x).length + 3*capacity M n + 6)^2 +
          Q.cost + 1)^8 * M.cost^6) := by
  let u := MultiTapeTM.frame x
  let B := capacity M n
  have hp : (prepend u B).cost ≤ (KM + 6*3^42*65*241) * (u.length+3*B+6)^2 := by
    apply (cost_boundedM_le _ (lf u B) B).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [putPrefix,pcount,pcount_putW,pcount_mvL]; omega
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_wordMP _))
  apply (MLoop.cost_loopMachine_le_pow ..).trans
  apply Nat.mul_le_mul_right
  apply (loopC_le ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change u.length + n + (prepend u B).cost + Q.cost + 1 ≤ _
  dsimp [u,B] at *
  omega

end Foundations.GenericThresholdSig.KeyLoop
