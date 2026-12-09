import Definitions.Def_Foundations_DistinctECB
import Definitions.Def_Foundations_PRFOutputBlocksTape

/-! # Packing runtime ECB blocks for a re-entrant block-cipher evaluator
Both directions of ECB have the same queue format. The input on tape 38
contains the actual message, while the key stays on tape 10. -/
namespace Foundations.DistinctECB.Queue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open RevocationTree.SenderPrep (arg emit emit_law emit_lf emit_cf)

def pack (pw : List Bool) (n N : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | t+1 => .prim (.copy 4 10) ⨾ .prim (.clear 5) ⨾ mvL 5 38 n ⨾ emit pw N ⨾ pack pw n N t

theorem flags (pw : List Bool) (n N t : ℕ) : (pack pw n N t).LoopFree ∧ (pack pw n N t).CoinFree := by
  induction t with
  | zero => exact ⟨trivial,rfl⟩
  | succ t ih =>
    obtain ⟨hl,hc⟩ := ih
    have a := cf_mvL (5:Fin 42) 38 n
    have b := emit_cf pw N
    simp only [CoinFree] at *
    simp [pack,LoopFree,coinFreeB,lf_mvL,emit_lf, *]

theorem packed (pw : List Bool) (n N : ℕ) (xs : List (List Bool)) (s : Store 42)
    (h38 : s 38 = xs.flatten) (h7 : s 7 = []) (hw : ∀ x ∈ xs, x.length = n)
    (ha : ∀ x ∈ xs, (arg pw (s 10) x).length ≤ N) :
    run (pack pw n N xs.length) s 41 = s 41 ++ encodeTuple (xs.map (arg pw (s 10))) := by
  induction xs generalizing s with
  | nil => simp [pack,run_nop,encodeTuple_nil]
  | cons x xs ih =>
    have hl := hw x (.head ..)
    let v := Function.update (Function.update (Function.update s 4 (s 10)) 5 x) 38 xs.flatten
    have step : run (mvL (5:Fin 42) 38 n) (Function.update (Function.update s 4 (s 10)) 5 []) = v := by
      rw [run_mvL (by decide : (5:Fin 42) ≠ 38)]
      simpa [v,h38,← hl,List.flatten_cons]
    obtain ⟨he7,he10,he38,he41⟩ := emit_law pw N v (by simpa [v] using h7)
      (by simpa [v] using ha x (.head ..))
    simp only [List.length_cons,pack,run_seq,run_prim,Prim.apply,step]
    rw [ih _ (by simpa [v] using he38) he7 (fun y hy => hw y (.tail _ hy))
      (fun y hy => by simpa [he10,v] using ha y (.tail _ hy)),he41,he10]
    simp [v,encodeTuple_cons,List.append_assoc]

def core (pw : List Bool) (n N t : ℕ) := (.prim (.copy 38 11) : Prog 42) ⨾ pack pw n N t
noncomputable def machine (pw : List Bool) (n N t : ℕ) := parseM [9,10,11] (core pw n N t) N N

theorem core_flags (pw : List Bool) (n N t : ℕ) : (core pw n N t).LoopFree ∧ (core pw n N t).CoinFree :=
  ⟨⟨trivial,(flags ..).1⟩,(flags ..).2⟩

theorem machine_run (pp pw k : List Bool) (n N : ℕ) (xs : List (List Bool))
    (hi : (encodeTuple [pp,k,xs.flatten]).length ≤ N) (hw : ∀ x ∈ xs, x.length = n)
    (ha : ∀ x ∈ xs, (arg pw k x).length ≤ N) :
    (machine pw n N xs.length).run (encodeTuple [pp,k,xs.flatten]) =
      PMF.pure (encodeTuple (xs.map (arg pw k))) := by
  have hi' := hi
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at hi'
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (core_flags ..).1 (core_flags ..).2 _ _
    [pp,k,xs.flatten] rfl (by simp [List.length_flatten] at hi' ⊢;omega) hi,core,run_seq,run_prim]
  rw [packed _ _ _ xs _ (by simp [Prim.apply,ld,updApp]) (by simp [Prim.apply,ld,updApp]) hw
    (by simpa [Prim.apply,ld,updApp] using ha)]
  simp [Prim.apply,ld,updApp]

theorem count (pw : List Bool) (n N t : ℕ) :
    pcount (pack pw n N t) ≤ t*(22*N+4*n+pw.length+20)+1 := by
  induction t with
  | zero => simp [pack,nop,pcount]
  | succ t ih =>
    simp only [pack,emit,pcount,pcount_mvL,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
    rw [Nat.succ_mul t];omega

theorem cost (pw : List Bool) (n N t : ℕ) :
    (machine pw n N t).cost ≤ KM*(30*N+t*(22*N+4*n+pw.length+20)+20)^2 := by
  apply (cost_parseM_le _ (core_flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := count pw n N t
  simp only [core,pcount,List.length_cons,List.length_nil]
  omega

end Foundations.DistinctECB.Queue
