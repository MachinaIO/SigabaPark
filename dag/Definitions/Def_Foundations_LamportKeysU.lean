import Definitions.Def_Foundations_LamportMap

/-!
# Sampling independent Lamport secret words on tapes

Each round draws fresh coins, appends one framed word to the output tape, and
clears its scratch tapes. The store law admits an arbitrary prefix and leaves
the caller's other state available. Zero-bit keys each contribute one delimiter.
-/
namespace Foundations.LamportKeysU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def keys (n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | k+1 => coinsL 38 37 n ⨾ frmN 41 38 n ⨾ keys n k

theorem lf (n : ℕ) : ∀ k, (keys n k).LoopFree
  | 0 => trivial
  | k+1 => ⟨lf_coinsL ..,lf_frmN ..,lf n k⟩

theorem count (n : ℕ) : ∀ k, pcount (keys n k) = k*(8*n+3)+1
  | 0 => by simp [keys,Prog.nop,pcount]
  | k+1 => by simp only [keys,pcount,pcount_coinsL,pcount_frmN,count n k];ring

theorem law_keys (n : ℕ) : ∀ (k : ℕ) (s : Store 42), s 37 = [] → s 38 = [] →
    law (keys n k) s = (uniformWords n k).map
      (fun xs => Function.update s 41 (s 41 ++ encodeTuple xs)) := by
  intro k
  induction k with
  | zero =>
    intro s _ _
    rw [keys,law_eq_run_of_coinFree _ (by rfl),run_nop,uniformWords,PMF.pure_map]
    simp [encodeTuple_nil,Function.update_eq_self]
  | succ k ih =>
    intro s hb hr
    rw [keys,law_seq,law_coinsL (by decide) n s hb,PMF.bind_map,uniformWords,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    have hn := BitString.length_of_mem_support_uniformList hw
    simp only [Function.comp_apply,hr,List.nil_append]
    rw [law_seq,law_eq_run_of_coinFree _ (cf_frmN ..),run_frmN (by decide) n _
      (by simpa using hn.le), PMF.pure_bind]
    have e : Function.update (Function.update (Function.update s 38 w) 41
        ((Function.update s (38 : Fin 42) w) 41 ++ MultiTapeTM.frame
        ((Function.update s (38 : Fin 42) w) 38))) 38 [] =
        Function.update s 41 (s 41 ++ MultiTapeTM.frame w) := by
      funext i
      by_cases h1 : i = 38 <;> by_cases h2 : i = 41 <;>
        simp_all [Function.update_apply]
    rw [e,ih _ (by simpa using hb) (by simpa using hr),PMF.map_comp]
    congr 1
    funext xs
    simp [encodeTuple_cons,List.append_assoc]

noncomputable def machine (n k L : ℕ) : Machine := pM (keys n k) L

theorem machine_run (n k L : ℕ) (x : List Bool) (h : x.length ≤ L) :
    (machine n k L).run x = (uniformWords n k).map encodeTuple := by
  rw [machine,run_pM_law _ (lf ..) _ _ h,law_keys n k _ (by rfl) (by rfl),PMF.map_comp]
  congr 1

theorem machine_cost (n k L : ℕ) :
    (machine n k L).cost ≤ KM*(L+(k*(8*n+3)+1)+1)^2 := by
  simpa only [machine,count] using cost_pM_le (keys n k) (lf ..) L

end Foundations.LamportKeysU
