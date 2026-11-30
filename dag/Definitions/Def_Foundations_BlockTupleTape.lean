import Definitions.Def_Foundations_CBCKeyedBlocks

/-! # Serialize equal-width raw blocks for a Foundations prefix-free PRF call -/
namespace Foundations.BlockTupleTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashComposeMachineView

def scan (n : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | L+1 => .ifBlank 0 (nop 41) (mvL 1 0 n ⨾ frmL 41 n [1] ⨾ scan n L)

theorem flags (n L : ℕ) : (scan n L).LoopFree ∧ (scan n L).CoinFree := by
  induction L with
  | zero => exact ⟨trivial,rfl⟩
  | succ L ih =>
    refine ⟨⟨trivial,lf_mvL ..,lf_frmL ..,ih.1⟩,?_⟩
    have h := cf_mvL (1:Fin 42) 0 n
    have t := cf_frmL (41:Fin 42) n [1]
    simp only [Prog.CoinFree] at *
    simp [scan,coinFreeB,nop,h,t,ih.2]

theorem run_scan (n : ℕ) (hn : 0<n) (L : ℕ) (xs : List W) (hw : ∀ x ∈ xs,x.length=n)
    (hl : xs.length ≤ L) (s : Store 42) (hi : s 0=xs.flatten) (hz : s 1=[]) :
    (scan n L).run s 41=s 41++encodeTuple xs := by
  induction L generalizing xs s with
  | zero => obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by omega);simp [scan,run_nop,encodeTuple_nil]
  | succ L ih =>
    cases xs with
    | nil => simp [scan,run_ifBlank,hi,run_nop,encodeTuple_nil]
    | cons x xs =>
      have h : x.length=n := hw x (by simp)
      have ne : x++xs.flatten ≠ [] := by intro hc;have e := congrArg List.length hc;simp only [List.length_append,List.length_nil] at e;omega
      have rest : ∀ w ∈ xs,w.length=n := fun w hm => hw w (by simp [hm])
      have take : (x++xs.flatten).take n=x := by rw [←h,List.take_left]
      have drop : (x++xs.flatten).drop n=xs.flatten := by rw [←h,List.drop_left]
      rw [scan,run_ifBlank,if_neg (by simpa [hi] using ne),run_seq,run_mvL (by decide : (1:Fin 42)≠0),
        run_seq,run_frmL_full 41 n [1] _ (by decide) (by decide) (by intro i hm;simp at hm;subst i;simp [hi,hz,take,h])]
      rw [ih xs rest (by simpa using hl) _ (by simp [clrL,hi,drop]) (by simp [clrL])]
      simp [hi,hz,take,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

noncomputable def machine (n L : ℕ) := boundedM (scan n L) (L*n)

theorem law (n L : ℕ) (hn : 0<n) (q : WordHashEncoder.Domain (CBCKeyedBlocks.lengths n L)) :
    (machine n L).run q.val=PMF.pure (encodeTuple (ANSIRawMachine.chunk n hn q.val)) := by
  obtain ⟨flat,width,count⟩ := CBCKeyedBlocks.info hn q
  have bound : q.val.length ≤ L*n := by rw [←flat,CBC.length_flatten_of _ _ width];gcongr
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega),
    run_scan n hn L _ width count _ (by simp [inputStore,flat]) (by simp [inputStore])]
  simp [inputStore]

def embed (n L : ℕ) (hn : 0<n) : WordHashEncoder.Domain (CBCKeyedBlocks.lengths n L) ↪ List W :=
  ⟨fun q => ANSIRawMachine.chunk n hn q.val,fun {a b} eq => Subtype.ext <|
    (CBCKeyedBlocks.info hn a).1.symm.trans ((congrArg List.flatten eq).trans (CBCKeyedBlocks.info hn b).1)⟩

end Foundations.BlockTupleTape
