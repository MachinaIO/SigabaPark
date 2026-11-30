import Definitions.Def_Foundations_BirthdayPacked
import Definitions.Def_Foundations_Impl_GenericThresholdSig_MapLoop

namespace Foundations.BirthdayUnpack
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP BirthdayRecordTape
open MultiTapeTM

def width (n t : ℕ) := 2*t+1+n
def one (n t : ℕ) : Prog 42 :=
  .prim (.clear 4) ⨾ .prim (.clear 5) ⨾ rdN 4 0 39 (width n t+1) ⨾ rdN 5 4 39 (t+1) ⨾
  mvL 41 4 n ⨾ mvL 41 5 t

theorem one_run (n t : ℕ) (m h rest : W) (hm : m.length = n) (hh : h.length = t)
    (s : Store 42) (hs : s 0 = frame (frame h ++ m) ++ rest) (hd : s 39 = []) :
    (one n t).run s 0 = rest ∧ (one n t).run s 39 = [] ∧ (one n t).run s 41 = s 41 ++ (m ++ h) := by
  simp only [one,run_seq,run_prim]
  rw [run_rdN (o := (4:Fin 42)) (x := 0) (d := 39) (by decide) (by decide) (by decide) (frame h ++ m) rest _ _
    (by simpa [Prim.apply] using hs) (by simpa [Prim.apply] using hd) (by simp [width,hm,hh])]
  rw [run_rdN (o := (5:Fin 42)) (x := 4) (d := 39) (by decide) (by decide) (by decide) h m _ _ (by simp [Prim.apply])
    (by simpa [Prim.apply] using hd) (by omega)]
  simp [run_mvL (by decide : (41:Fin 42) ≠ 4),run_mvL (by decide : (41:Fin 42) ≠ 5),
    Prim.apply,← hm,← hh,hd,List.append_assoc]

def code (n t : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | k+1 => one n t ⨾ code n t k

def records {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool) (v : Fin k → Fin n → Bool) :=
  List.ofFn fun i => frame (List.ofFn (H (v i))) ++ List.ofFn (v i)

theorem run_code {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool) (v : Fin k → Fin n → Bool)
    (s : Store 42) (hs : s 0 = encodeTuple (records H v)) (hd : s 39 = []) :
    (code n t k).run s 41 = s 41 ++ BirthdayPacked.pack H v := by
  induction k generalizing s with
  | zero => simp [code,run_nop,BirthdayPacked.pack]
  | succ k ih =>
    have hx : records H v = (frame (List.ofFn (H (v 0))) ++ List.ofFn (v 0)) :: records H (Fin.tail v) :=
      List.ofFn_succ
    rw [hx,encodeTuple_cons] at hs
    obtain ⟨hr,hd',ha⟩ := one_run n t _ _ _ (List.length_ofFn ..) (List.length_ofFn ..) s hs hd
    rw [code,run_seq,ih (Fin.tail v) _ hr hd',ha]
    simp [BirthdayPacked.pack,List.append_assoc]

theorem lf (n t : ℕ) : ∀ k, (code n t k).LoopFree
  | 0 => trivial
  | k+1 => ⟨⟨trivial,trivial,lf_rdN ..,lf_rdN ..,lf_mvL ..,lf_mvL ..⟩,lf n t k⟩

theorem cf (n t : ℕ) : ∀ k, (code n t k).CoinFree
  | 0 => rfl
  | k+1 => by
    have h : (one n t).CoinFree := by
      simp only [one,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
      exact ⟨trivial,trivial,cf_rdN ..,cf_rdN ..,cf_mvL ..,cf_mvL ..⟩
    exact Bool.and_eq_true_iff.mpr ⟨h,cf n t k⟩

def bound (k n t : ℕ) := k*(2*(width n t)+1)
theorem length_records {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool) (v : Fin k → Fin n → Bool) :
    (encodeTuple (records H v)).length = bound k n t := by
  induction k with
  | zero => simp [records,bound,encodeTuple_nil]
  | succ k ih =>
    have hx : records H v = _ :: records H (Fin.tail v) := List.ofFn_succ
    rw [hx,encodeTuple_cons,List.length_append,ih]
    simp [width,bound,Nat.succ_mul,MultiTapeTM.length_frame]; omega

noncomputable def machine (k n t : ℕ) := boundedM (code n t k) (bound k n t)
theorem law {n t k : ℕ} (H : (Fin n → Bool) → Fin t → Bool) (v : Fin k → Fin n → Bool) :
    (machine k n t).run (encodeTuple (records H v)) = PMF.pure (BirthdayPacked.pack H v) := by
  rw [machine,run_boundedM _ (lf ..) (cf ..), List.take_of_length_le (by rw [length_records]; omega),
    run_code H v _ (by simp [inputStore]) (by simp [inputStore])]
  simp [inputStore]

theorem pcount_code (n t : ℕ) : ∀ k, (code n t k).pcount =
    1+k*(2+(rdN (4:Fin 42) 0 39 (width n t+1)).pcount+(rdN (5:Fin 42) 4 39 (t+1)).pcount+
      (2*n+1)+(2*t+1))
  | 0 => by simp [code,Prog.nop,pcount]
  | k+1 => by
    simp only [code,pcount,pcount_code n t k,one,pcount_mvL,Nat.succ_mul]
    omega

end Foundations.BirthdayUnpack
