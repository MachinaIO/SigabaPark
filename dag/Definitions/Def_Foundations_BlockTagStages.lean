import Definitions.Def_Foundations_CMACKeyedInput

/-! # Framing and truncation stages for block MAC evaluation -/
namespace Foundations.BlockTagStages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM CMACDoubling

def carryP (job : W) (T : ℕ) : Prog 42 :=
  putW 41 (MultiTapeTM.frame job) ⨾ frmL 41 T [0]

theorem carry_flags (job : W) (T : ℕ) : (carryP job T).LoopFree ∧ (carryP job T).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)⟩

theorem carry_law (job q : W) (T : ℕ) (hq : q.length ≤ T) :
    (boundedM (carryP job T) T).run q = PMF.pure (encodeTuple [job,q]) := by
  rw [run_boundedM _ (carry_flags ..).1 (carry_flags ..).2,List.take_of_length_le (by omega),
    carryP,run_seq,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa [inputStore] using hq)]
  simp [inputStore,encodeTuple_cons job]

def cutP (w : ℕ) : Prog 42 := mvL 2 1 w ⨾ frmL 41 w [2]

theorem cut_flags (w : ℕ) : (cutP w).LoopFree ∧ (cutP w).CoinFree :=
  ⟨⟨lf_mvL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (cf_frmL ..)⟩

noncomputable def cut (n w : ℕ) := parseM [1] (cutP w) (n+1) (2*n+1)

theorem cut_law (n w : ℕ) (x : W) (hx : x.length ≤ n) :
    (cut n w).run (encodeTuple [x]) = PMF.pure (encodeTuple [x.take w]) := by
  rw [cut,run_parseM _ (by unfold Reserved;decide) _ (cut_flags ..).1 (cut_flags ..).2 _ _ _ rfl
    (by intro a ha;simp at ha;subst a;omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [cutP,run_seq,run_mvL (by decide : (2:Fin 42) ≠ 1)]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simp [ld,updApp])]
  simp [ld,updApp]

theorem digest_width (n : ℕ) (f : W → W) (hf : ∀ x : W,x.length=n → (f x).length=n)
    (s : W) (hs : s.length=n) (xs : List W) (hx : ∀ x ∈ xs,x.length=n) :
    (CBCTagTape.digest f s xs).length=n := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a xs ih =>
    apply ih _ (hf _ (by simpa using hx a (by simp)))
    intro x h;exact hx x (by simp [h])

end Foundations.BlockTagStages
