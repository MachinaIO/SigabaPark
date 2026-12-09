import Definitions.Def_Foundations_BirthdayRecordTape
import SigabaNeoStd.Machines.Compose.LinCost

/-! Boneh–Shoup Lemma 8.2. Compile the search of a precomputed table to one
fixed nine-tape machine. Only the upper triangle of record indices is tested.
Every reported pair uses the CR game's two-word tuple encoding. -/
namespace Foundations.BirthdaySearchMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing BirthdayRecordTape

def pairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun j => (List.range j).map fun i => (i,j)

theorem mem_pairs (k i j : ℕ) : (i,j) ∈ pairs k ↔ i < j ∧ j < k := by
  simp [pairs]; tauto

def code (n t : ℕ) : List (ℕ × ℕ) → Prog 9
  | [] => Prog.nop 2
  | (i,j)::ps => code n t ps ⨾ test n t i j

def select (n t : ℕ) (w : W) : List (ℕ × ℕ) → W → W
  | [], a => a
  | (i,j)::ps, a =>
    if accept w n t i j then encodeTuple [msg w n t i,msg w n t j] else select n t w ps a

theorem run_code (n t : ℕ) (ps : List (ℕ × ℕ)) (s : Store 9) :
    (code n t ps).run s 0 = s 0 ∧ (code n t ps).run s 2 = select n t (s 0) ps (s 2) := by
  induction ps with
  | nil => simp [code,select,run_nop]
  | cons a ps ih =>
    obtain ⟨i,j⟩ := a
    simpa only [code,run_seq,ih.1,ih.2,select] using test_law n t i j ((code n t ps).run s)

theorem chosen (n t : ℕ) (w : W) (ps : List (ℕ × ℕ)) (a : W)
    (h : ∃ e ∈ ps, accept w n t e.1 e.2) :
    ∃ i j, (i,j) ∈ ps ∧ accept w n t i j ∧ select n t w ps a = encodeTuple [msg w n t i,msg w n t j] := by
  induction ps with
  | nil => simp at h
  | cons e ps ih =>
    obtain ⟨i,j⟩ := e
    by_cases he : accept w n t i j
    · exact ⟨i,j,by simp,he,by simp [select,he]⟩
    · obtain ⟨z,hz,ha⟩ := h
      rcases List.mem_cons.mp hz with rfl | hm
      · exact (he ha).elim
      · obtain ⟨l,r,hl,hr,hw⟩ := ih ⟨z,hm,ha⟩
        exact ⟨l,r,List.mem_cons_of_mem _ hl,hr,by simp [select,he,hw]⟩

theorem lf (n t : ℕ) (ps : List (ℕ × ℕ)) : (code n t ps).LoopFree := by
  induction ps with
  | nil => trivial
  | cons a ps ih => exact ⟨ih,test_lf ..⟩
theorem cf (n t : ℕ) (ps : List (ℕ × ℕ)) : (code n t ps).CoinFree := by
  induction ps with
  | nil => rfl
  | cons a ps ih => exact (Bool.and_eq_true_iff).mpr ⟨ih,test_cf ..⟩

def count (k n t : ℕ) := 1+k*k*(32*(1+n+t+(2*k)*(n+t)))

theorem count_le (k n t : ℕ) : (code n t (pairs k)).pcount ≤ count k n t := by
  let C := 32*(1+n+t+(2*k)*(n+t))
  have h (ps : List (ℕ × ℕ)) (hp : ∀ e ∈ ps, e.1 ≤ k ∧ e.2 ≤ k) :
      (code n t ps).pcount ≤ 1+ps.length*C := by
    induction ps with
    | nil => simp [code,Prog.nop,pcount]
    | cons e ps ih =>
      obtain ⟨i,j⟩ := e
      obtain ⟨hi,hj⟩ := hp (i,j) (by simp)
      have ht := (test_count n t i j).trans (show 32*(1+n+t+(i+j)*(n+t)) ≤ C by
        dsimp [C]; gcongr; omega)
      have hh := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
      simp only [code,pcount,List.length_cons,Nat.succ_mul]; omega
  have hk (v : List ℕ) (hv : ∀ j ∈ v,j ≤ k) :
      (v.flatMap fun j => (List.range j).map fun i => (i,j)).length ≤ v.length*k := by
    induction v with
    | nil => simp
    | cons j v ih =>
      have h1 := hv j (by simp)
      have h2 := ih (fun a ha => hv a (by simp [ha]))
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,List.length_cons,Nat.succ_mul]
      omega
  have hlen : (pairs k).length ≤ k*k := by
    simpa [pairs] using hk (List.range k) (fun j hj => (List.mem_range.mp hj).le)
  exact (h (pairs k) (by rintro ⟨i,j⟩ h; obtain ⟨h₁,h₂⟩ := (mem_pairs ..).mp h; exact ⟨(h₁.trans h₂).le,h₂.le⟩)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)

noncomputable def machine (k n t : ℕ) := (code n t (pairs k)).toMachine 0 2 (k*(n+t))

theorem law (k n t : ℕ) (w : W) (hw : w.length ≤ k*(n+t)) :
    (machine k n t).run w = PMF.pure (select n t w (pairs k) []) := by
  rw [machine,run_toMachine _ (ElGamalM.wf_of_lf _ (lf ..)) _ _ _ _ hw,
    law_eq_run_of_coinFree _ (cf ..),PMF.pure_map]
  simpa [inputStore] using congrArg PMF.pure (run_code n t (pairs k) (inputStore (0:Fin 9) w)).2

def budget (k n t : ℕ) :=
  let c := count k n t
  let B := k*(n+t)
  let S := 60*c+4
  2*B+2+c*(2*(B+c)+5)+(2*(B+c)+2)+6*S*3^9*(4+4*9+S)

theorem cost (k n t : ℕ) : (machine k n t).cost ≤ budget k n t := by
  let P := code n t (pairs k)
  let B := k*(n+t)
  let c := count k n t
  have hc : P.pcount ≤ c := count_le ..
  have hS := (DHM.size_le_of_loopFree (lf n t (pairs k))).trans (Nat.mul_le_mul_left 60 hc)
  change P.size ≤ 60*c at hS
  have ht := timeBound_le_pcount P (lf ..) B
  have hl := lenBound_le_pcount P (lf ..) B
  have hbits : Machine.entryBits 9 (P.size+4) 0 ≤ 4+4*9+(60*c+4) := by
    have hh := Nat.size_le.mpr (Nat.lt_two_pow_self (n := P.size+4))
    simp [Machine.entryBits,show Nat.size 0 = 0 by decide]; omega
  have hD := Nat.mul_le_mul (Nat.mul_le_mul_right (3^9) (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hS 4))) hbits
  have hT : P.timeBound B ≤ c*(2*(B+c)+5) := ht.trans (Nat.mul_le_mul hc (by omega))
  change (P.toMachine 0 2 B).cost ≤ _
  rw [cost_toMachine]
  simp only [totalTime,pow_zero,Nat.mul_one]
  change _ ≤ 2*B+2+c*(2*(B+c)+5)+(2*(B+c)+2)+6*(60*c+4)*3^9*(4+4*9+(60*c+4))
  omega

end Foundations.BirthdaySearchMachine
