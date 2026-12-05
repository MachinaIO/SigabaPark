import Definitions.Def_Foundations_PKE_HybridDriverCost

/-! # Admission of bounded encryption and decryption queries on the shared tapes

The first two private-state fields are the schedule and ciphertext log. A scan
consumes one frame per slot, rejecting at capacity and, on the decryption
channel, at a matching ciphertext. This includes empty ciphertext frames.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM EtMR

def admitScan (dec : Bool) (W : ℕ) : ℕ → Prog 42
  | 0 => .prim (.clear 29)
  | n + 1 => .ifBlank 9 (NumberKit.emitW 29 [true])
      (.prim (.clear 17) ⨾ rdN 17 9 21 W ⨾
        (if dec then .prim (.eq 39 17 22) else .prim (.clear 22)) ⨾
        .ifBit 22 (.prim (.clear 29)) (admitScan dec W n))

theorem admitScan_result (dec : Bool) (W : ℕ) : ∀ (n : ℕ) (cs : History) (s : Store 42),
    (∀ c ∈ cs, c.length < W) → s 9 = encodeTuple cs → s 21 = [] → s 29 = [] →
    Prog.run (admitScan dec W n) s 29 = if cs.length < n ∧ (dec = false ∨ s 39 ∉ cs)
      then [true] else [] := by
  intro n
  induction n with
  | zero => intros; simp [admitScan, run_prim, Prim.apply]
  | succ n ih =>
    intro cs s hW h9 h21 h29
    rw [admitScan, run_ifBlank]
    cases cs with
    | nil => simp [h9, encodeTuple_nil, NumberKit.run_emitW, h29]
    | cons c cs =>
      rw [encodeTuple_cons] at h9
      have hn : s 9 ≠ [] := by rw [h9]; simp [MultiTapeTM.frame]
      rw [if_neg hn, run_seq, run_prim, run_seq, run_rdN (o := (17 : Fin 42)) (x := 9)
        (d := 21) (by decide) (by decide) (by decide) c (encodeTuple cs) W _
        (by simpa [Prim.apply] using h9) (by simpa [Prim.apply] using h21) (hW c (by simp)),
        run_seq]
      have ht : ∀ a ∈ cs, List.length a < W := fun a ha => hW a (List.mem_cons_of_mem _ ha)
      cases dec <;> simp only [Bool.false_eq_true, if_false, if_true, run_prim, Prim.apply, run_ifBit,
        Function.update_self, Function.update_of_ne (by decide : (39 : Fin 42) ≠ 9),
        Function.update_of_ne (by decide : (39 : Fin 42) ≠ 17),
        Function.update_of_ne (by decide : (17 : Fin 42) ≠ 9), List.nil_append, hd, List.headD_nil,
        List.headD_cons, decide_eq_true_eq]
      · simp [Function.update_apply]
        rw [ih cs _ ht (by simp) (by simpa using h21) (by simpa using h29)]
        simp
      · by_cases he : s 39 = c
        · simp [he, run_prim, Prim.apply]
        · simp [Function.update_apply, he]
          rw [ih cs _ ht (by simp) (by simpa using h21) (by simpa using h29)]
          simp [he]

theorem admitScan_lf (dec : Bool) (W : ℕ) : ∀ n, (admitScan dec W n).LoopFree
  | 0 => trivial
  | n+1 => ⟨DHM.lf_emitW .., trivial, lf_rdN .., by cases dec <;> trivial,
      trivial, admitScan_lf dec W n⟩

theorem admitScan_cf (dec : Bool) (W : ℕ) : ∀ n, (admitScan dec W n).CoinFree
  | 0 => rfl
  | n+1 => cf_ifBlank' (NumberKit.coinFree_emitW ..) (cf_seq2 rfl (cf_seq2 (cf_rdN ..)
      (cf_seq2 (by cases dec <;> rfl) (cf_ifBit' rfl (admitScan_cf dec W n)))))

theorem admitScan_count (dec : Bool) (W : ℕ) : ∀ n,
    pcount (admitScan dec W n) = n * (8 * W + 9) + 1
  | 0 => by simp [admitScan, pcount]
  | n+1 => by cases dec <;> simp [admitScan, pcount, pcount_rdN, DHM.pcount_emitW, admitScan_count] <;> ring

/-- Register 39 holds the submitted query. Register 29 receives the decision. -/
def admission (dec : Bool) (W n : ℕ) : Prog 42 :=
  .prim (.copy 8 2) ⨾ rdN 6 8 21 W ⨾ rdN 9 8 21 W ⨾ admitScan dec W n

theorem admission_result (dec : Bool) (W n j : ℕ) (s : Private) (t : Store 42)
    (h2 : t 2 = stateWord j s) (h6 : t 6 = []) (h9 : t 9 = []) (h21 : t 21 = [])
    (h29 : t 29 = []) (ha : (schedule j s.2.length).length < W)
    (hl : (encodeTuple s.2).length < W) (he : ∀ c ∈ s.2, c.length < W) :
    Prog.run (admission dec W n) t 29 =
      if s.2.length < n ∧ (dec = false ∨ t 39 ∉ s.2) then [true] else [] := by
  have hst : t 2 = MultiTapeTM.frame (schedule j s.2.length) ++
      (MultiTapeTM.frame (encodeTuple s.2) ++ MultiTapeTM.frame s.1) := by
    simp [h2, stateWord, encodeTuple_cons, encodeTuple_nil]
  simp only [admission, run_seq, run_prim, Prim.apply]
  rw [run_rdN (o := (6 : Fin 42)) (x := 8) (d := 21) (by decide) (by decide) (by decide)
    _ _ W _ (by simpa using hst) (by simpa using h21) ha,
    run_rdN (o := (9 : Fin 42)) (x := 8) (d := 21) (by decide) (by decide) (by decide)
    (encodeTuple s.2) (MultiTapeTM.frame s.1) W _ (by simp) (by simpa using h21) hl,
    admitScan_result dec W n s.2 _ he (by simp [h9]) (by simpa using h21) (by simpa using h29)]
  simp

theorem admission_lf (dec : Bool) (W n : ℕ) : (admission dec W n).LoopFree :=
  ⟨trivial, lf_rdN .., lf_rdN .., admitScan_lf ..⟩

theorem admission_cf (dec : Bool) (W n : ℕ) : (admission dec W n).CoinFree :=
  cf_seq2 rfl (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) (admitScan_cf ..)))

theorem admission_count (dec : Bool) (W n : ℕ) :
    pcount (admission dec W n) = n * (8 * W + 9) + 16 * W + 6 := by
  simp only [admission, pcount, admitScan_count, pcount_rdN]
  omega

end Foundations.PKE.HybridRelay
