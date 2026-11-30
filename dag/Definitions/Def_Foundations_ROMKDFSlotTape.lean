import Definitions.Def_Foundations_ROMKDFReduction
import Definitions.Def_Foundations_GlueP

/-! # Selecting a KDF query from a clocked recorder
The parser reads variable-width frames, including empty queries. An exhausted log gives
the empty word. The recorder clock bounds the length of its entire serialized output.
-/
namespace Foundations.ROMKDF.SlotTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGMHM ROM

def prog (n : ℕ) : ℕ → Prog 42
  | 0 => .ifBlank 0 (.prim (.clear 41)) (rdN 41 0 39 (n+1))
  | j+1 => .ifBlank 0 (.prim (.clear 41))
      (rdN 1 0 39 (n+1) ⨾ prog n j)

theorem lf (n : ℕ) : ∀ j, (prog n j).LoopFree
  | 0 => ⟨trivial,lf_rdN ..⟩
  | j+1 => ⟨trivial,lf_rdN ..,lf n j⟩

theorem cf (n : ℕ) : ∀ j, (prog n j).CoinFree
  | 0 => by simpa [prog,Prog.CoinFree,Prog.coinFreeB] using cf_rdN (41 : Fin 42) 0 39 (n+1)
  | j+1 => by
    have h := cf_rdN (1 : Fin 42) 0 39 (n+1)
    have ih := cf n j
    simp_all [prog,Prog.CoinFree,Prog.coinFreeB]

theorem count (n j : ℕ) : pcount (prog n j) ≤ (j+1)*(8*n+14) := by
  induction j with
  | zero => simp [prog,pcount,pcount_rdN]; omega
  | succ j ih => simp only [prog,pcount,pcount_rdN]; simp only [Nat.add_mul,one_mul] at *; omega

private theorem exec (n j : ℕ) (ws : List Word) (s : Store 42)
    (hin : s 0 = encodeTuple ws) (ho : s 41=[]) (hd : s 39=[])
    (len : (encodeTuple ws).length ≤ n) : run (prog n j) s 41 = ws.getD j [] := by
  induction j generalizing ws s with
  | zero =>
    cases ws with
    | nil => simp [prog,run_ifBlank,hin,encodeTuple_nil,run_prim,Prim.apply]
    | cons w ws =>
      have hw : w.length < n+1 := by simp [encodeTuple_cons,length_frame] at len; omega
      have ne : s 0 ≠ [] := by
        intro e; rw [e] at hin; have := congrArg List.length hin
        simp [encodeTuple_cons,length_frame] at this; omega
      rw [prog,run_ifBlank,if_neg ne,run_rdN (by decide) (by decide) (by decide) w
        (encodeTuple ws) _ s hin hd hw]
      simp [ho]
  | succ j ih =>
    cases ws with
    | nil => simp [prog,run_ifBlank,hin,encodeTuple_nil,run_prim,Prim.apply,List.getD]
    | cons w ws =>
      have hw : w.length < n+1 := by simp [encodeTuple_cons,length_frame] at len; omega
      have ne : s 0 ≠ [] := by
        intro e; rw [e] at hin; have := congrArg List.length hin
        simp [encodeTuple_cons,length_frame] at this; omega
      rw [prog,run_ifBlank,if_neg ne,run_seq,run_rdN (by decide) (by decide) (by decide) w
        (encodeTuple ws) _ s hin hd hw,List.getD_cons_succ]
      exact ih ws _ (by simp) (by simp [ho]) (by simp [hd]) (by simp [encodeTuple_cons] at len; omega)

noncomputable def machine (n j : ℕ) := pM (prog n j) n

theorem law (n j : ℕ) (ws : List Word) (len : (encodeTuple ws).length ≤ n) :
    (machine n j).run (encodeTuple ws) = PMF.pure (ws.getD j []) := by
  rw [machine,run_pM _ (lf ..) (cf ..) _ _ len,exec n j ws _ (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]) len]

theorem cost (n j : ℕ) : (machine n j).cost ≤ KM*(n+(j+1)*(8*n+14)+1)^2 := by
  apply (cost_pM_le _ (lf ..) n).trans
  gcongr
  exact count n j

noncomputable def single (B : Machine) (j : ℕ) := B.andThenLin (machine B.time j)

theorem selects (h : ROM.Params) (A : Machine 1) (B : Machine) (records : Records h A B) (j : ℕ) :
    Selects h A j (single B j) := by
  intro leak
  rw [single,Machine.run_andThenLin,records leak,PMF.bind_map,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro l hl
  apply law
  apply length_le_time_of_mem B (encodeTuple [ROMKDF.paramsWord h,leak])
  rw [records leak]
  exact (PMF.mem_support_map_iff ..).mpr ⟨l,hl,rfl⟩

theorem single_cost (B : Machine) (j : ℕ) : (single B j).cost ≤
    (500000*KM*24^2)*(1+B.cost+j)^5 := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul_left _ (cost B.time j)).trans
  let X := 1+B.cost+j
  have ht := B.time_le_cost
  have h1 : B.time+1 ≤ X := by dsimp [X]; omega
  have h2 : j+1 ≤ X := by dsimp [X]; omega
  have h3 : 8*B.time+14 ≤ 14*X := by omega
  have h4 := Nat.mul_le_mul h2 h3
  have hx : X ≤ X^2 := by exact Nat.le_self_pow (by decide) X
  have h5 : B.time+(j+1)*(8*B.time+14)+1 ≤ 24*X^2 := by nlinarith
  have h6 : B.cost ≤ X := by dsimp [X]; omega
  calc
    _ ≤ 500000*X*(KM*(24*X^2)^2) := by gcongr
    _ = _ := by change _ = (500000*KM*24^2)*X^5; ring

end Foundations.ROMKDF.SlotTape
