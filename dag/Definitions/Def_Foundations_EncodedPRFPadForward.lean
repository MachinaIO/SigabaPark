import Definitions.Def_Foundations_EncodedPRFBudget
import Definitions.Def_Foundations_EncodedPRFPadTape

/-! The concrete 10-star query handler. The input word stays on tape zero.
Tape three scans a copy while tape five accumulates the padded output. -/
namespace Foundations.EncodedPRFPadForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP EncodedPRFForward
open EncodedPRFPadTape (zeros)

def finish (n i : ℕ) : Prog 6 := .prim (.snoc 5 true) ⨾ zerosL 5 (zeros n i)
def scan (n : ℕ) : ℕ → ℕ → Prog 6
  | i,0 => finish n i
  | i,f+1 => .ifBlank 3 (finish n i) (.prim (.tail 3) ⨾ scan n (i+1) f)
def encoder (n T : ℕ) : Prog 6 := .prim (.copy 3 0) ⨾ .prim (.copy 5 0) ⨾ scan n 0 T

theorem shape (n i f : ℕ) : (scan n i f).LoopFree ∧ (scan n i f).CoinFree := by
  have hf (j : ℕ) : (finish n j).LoopFree ∧ (finish n j).CoinFree :=
    ⟨⟨trivial,lf_zerosL ..⟩, by have h := cf_zerosL (5 : Fin 6) (zeros n j); simpa [finish,Prog.CoinFree,Prog.coinFreeB] using h⟩
  induction f generalizing i with
  | zero => exact hf i
  | succ f ih =>
    refine ⟨⟨(hf i).1,trivial,(ih (i+1)).1⟩,?_⟩
    simpa only [scan,Prog.CoinFree,Prog.coinFreeB,Bool.true_and,Bool.and_eq_true] using
      And.intro (hf i).2 (ih (i+1)).2

theorem enc_shape (n T : ℕ) : (encoder n T).LoopFree ∧ (encoder n T).CoinFree :=
  ⟨⟨trivial,trivial,(shape ..).1⟩,by simpa [encoder,Prog.CoinFree,Prog.coinFreeB] using (shape n 0 T).2⟩

def store (q x y : W) : Store 6 := Function.update (Function.update (initial q) 3 x) 5 y

theorem step_law (n i f : ℕ) (q x y : W) (hx : x.length ≤ f) :
    run (scan n i f) (store q x y) =
      store q [] (y ++ true :: List.replicate (zeros n (i+x.length)) false) := by
  have doneAt (i : ℕ) : run (finish n i) (store q [] y) =
      store q [] (y ++ true :: List.replicate (zeros n i) false) := by
    rw [finish,run_seq,run_prim,run_zerosL]
    funext j
    fin_cases j <;> simp [Prim.apply,store,List.append_assoc]
  induction f generalizing i x with
  | zero => obtain rfl : x = [] := List.length_eq_zero_iff.mp (by omega); simpa [scan] using doneAt i
  | succ f ih =>
    rw [scan,run_ifBlank]
    cases x with
    | nil => simpa [store] using doneAt i
    | cons b xs =>
      simp only [store,Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
        Function.update_self,List.cons_ne_nil,↓reduceIte,run_seq,run_prim]
      have step : (Prim.tail 3).apply (store q (b::xs) y) = store q xs y := by
        funext j; fin_cases j <;> simp [Prim.apply,store]
      change (scan n (i+1) f).run ((Prim.tail 3).apply (store q (b::xs) y)) = _
      rw [step, ih (i+1) xs (by simpa using hx)]
      simp [store,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem clean_pad (n T : ℕ) (hn : 0 < n) : clean (encoder n T) (EncodedPRF.pad n) T := by
  intro q hq
  rw [encoder,run_seq,run_prim,run_seq,run_prim]
  have st : (Prim.copy 5 0).apply ((Prim.copy 3 0).apply (initial q)) = store q q q := by
    funext j; fin_cases j <;> simp [Prim.apply,store,Inline.layout]
  rw [st,step_law _ _ _ _ _ _ hq,Nat.zero_add]
  have pad : EncodedPRF.pad n q = q ++ true :: List.replicate (zeros n q.length) false := by
    have h₁ := Nat.mod_add_div q.length n
    have h₂ := Nat.mod_lt q.length hn
    have h₃ := Nat.lt_mul_div_succ q.length hn
    unfold EncodedPRF.pad Prog.padW
    rw [Prog.takeD_of_le _ _ (by simp; omega)]
    have he : (n*(q.length/n+1)-1+1)-(q.length+1) = zeros n q.length := by
      simp only [Nat.mul_add,Nat.mul_one,EncodedPRFPadTape.zeros] at *; omega
    simp [List.append_assoc,he]
  rw [pad]
  funext j
  fin_cases j <;> simp [store,Inline.layout]

theorem length_le (n T : ℕ) (hn : 0 < n) (q : W) (hq : q.length ≤ T) :
    (EncodedPRF.pad n q).length ≤ T+n := by
  rw [EncodedPRF.pad_len hn,Nat.mul_add,Nat.mul_one]
  have := Nat.mod_add_div q.length n
  omega

end Foundations.EncodedPRFPadForward
