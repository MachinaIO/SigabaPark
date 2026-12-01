import Definitions.Def_Foundations_FSPostTape

/-! # Challenge-vector splice at a run-time fork index in the ROM
The unary index comes from the first execution. Each consumed index bit
copies one original challenge and discards the corresponding replacement.
The remaining replacement challenges are appended in their original order. -/
namespace Foundations.FSIndexedSplice
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP
def consume (ℓ n : ℕ) : ℕ → Prog 42
  | 0 => mvL 41 3 n
  | k+1 => .ifBlank 1 (mvL 41 3 n) (.prim (.tail 1) ⨾ mvL 41 2 ℓ ⨾ mvL 4 3 ℓ ⨾ consume ℓ n k)
theorem shape (ℓ n k : ℕ) : (consume ℓ n k).LoopFree ∧ (consume ℓ n k).CoinFree := by
  induction k with
  | zero => exact ⟨lf_mvL ..,cf_mvL ..⟩
  | succ k ih =>
    refine ⟨⟨lf_mvL ..,trivial,lf_mvL ..,lf_mvL ..,ih.1⟩,?_⟩
    simp only [consume,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
    exact ⟨cf_mvL ..,cf_mvL ..,cf_mvL ..,ih.2⟩
private theorem walk (ℓ n : ℕ) : ∀ (k : ℕ) (s : Store 42), (s 1).length≤k → (s 3).length≤n →
    run (consume ℓ n k) s 41=s 41++(s 2).take ((s 1).length*ℓ)++(s 3).drop ((s 1).length*ℓ)
  | 0,s,hj,hn => by
    have e : s 1=[] := List.length_eq_zero_iff.mp (by omega)
    simp [consume,run_mvL (by decide : (41:Fin 42)≠3),Function.update_apply,e,List.take_of_length_le hn]
  | k+1,s,hj,hn => by
    rw [consume,run_ifBlank]
    cases e : s 1 with
    | nil => simp [run_mvL (by decide : (41:Fin 42)≠3),Function.update_apply,e,List.take_of_length_le hn]
    | cons b w =>
      rw [if_neg (by simp [e])]
      simp only [run_seq,run_prim,run_mvL (by decide : (41:Fin 42)≠2),run_mvL (by decide : (4:Fin 42)≠3)]
      rw [walk ℓ n k _ (by simp [Prim.apply,Function.update_apply,e] at *;omega)
        (by simp [Prim.apply,Function.update_apply];omega)]
      simp only [Prim.apply,Function.update_apply]
      simp [e,Nat.succ_mul,List.take_add,List.drop_drop,List.append_assoc,Nat.add_comm]
noncomputable def machine (k ℓ n : ℕ) := parseM [1,2,3] (consume ℓ n k) (k+n+1) (2*k+4*n+3)
theorem law (k ℓ n : ℕ) (idx old next : Word) (hi : idx.length≤k) (ho : old.length≤n) (hr : next.length≤n) :
    (machine k ℓ n).run (encodeTuple [idx,old,next])=
      PMF.pure (old.take (idx.length*ℓ)++next.drop (idx.length*ℓ)) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  rw [walk _ _ _ _ hi hr];rfl
theorem steps (ℓ n k : ℕ) : pcount (consume ℓ n k)≤(k+1)*(12*(ℓ+n+1)) := by
  induction k with
  | zero => simp [consume,pcount_mvL];omega
  | succ k ih => simp only [consume,pcount,pcount_mvL];nlinarith
theorem cost (k ℓ n : ℕ) : (machine k ℓ n).cost≤KM*(100*(k+1)*(k+ℓ+n+1))^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have := steps ℓ n k
  simp only [List.length_cons,List.length_nil];nlinarith
end Foundations.FSIndexedSplice
