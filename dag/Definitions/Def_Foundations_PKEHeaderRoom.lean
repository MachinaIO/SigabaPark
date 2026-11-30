import Definitions.Def_Foundations_PKEHeaderFetch

/-! Detect whether the persistent encryption log has room for another entry.
Every framed ciphertext counts, including an empty ciphertext. -/
namespace Foundations.PKE.HeaderRoom
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM
def test (C : ℕ) : ℕ → Prog 42
  | 0 => .prim (.clear 9)
  | n+1 => .ifBlank 10 (.prim (.clear 9) ⨾ .prim (.cons 9 true))
    (rdN 11 10 12 (C+1) ⨾ test C n)

theorem flags (C n : ℕ) : (test C n).LoopFree ∧ (test C n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    exact ⟨⟨⟨trivial,trivial⟩,lf_rdN ..,ih.1⟩,
      by simpa only [test,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true] using
        And.intro (cf_rdN (11:Fin 42) 10 12 (C+1)) ih.2⟩

theorem count (C n : ℕ) : (test C n).pcount ≤ n*(8*C+20)+1 := by
  induction n with
  | zero => simp [test,pcount]
  | succ n ih => simp only [test,pcount,pcount_rdN,Nat.succ_mul];ring_nf at ih ⊢;omega

theorem result (C n : ℕ) (cs : List (List Bool)) (s : Store 42)
    (hs : s 10=encodeTuple cs) (hd : s 12=[]) (hc : ∀ c∈cs,c.length≤C) :
    (test C n).run s 9=if cs.length<n then [true] else [] := by
  induction n generalizing cs s with
  | zero => simp [test,run_prim,Prim.apply]
  | succ n ih =>
    rw [test,run_ifBlank]
    cases cs with
    | nil => simp [hs,encodeTuple_nil,run_seq,run_prim,Prim.apply]
    | cons c cs =>
      rw [encodeTuple_cons] at hs
      have hn : s 10≠[] := by rw [hs];simp [MultiTapeTM.frame]
      rw [if_neg hn,run_seq,run_rdN (by decide) (by decide) (by decide) c (encodeTuple cs) _ _ hs hd
        (by have := hc c (by simp);omega),
        ih cs _ (by simp) (by simpa using hd) (fun v hv => hc v (by simp [hv]))]
      simp

theorem preserves (C n : ℕ) (j : Fin 42) (h9 : j≠9) (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) :
    (test C n).Preserves j := by
  induction n with
  | zero => simpa [test,Prog.Preserves,Prim.writes] using h9
  | succ n ih =>
    have h := HashSignS.pres_rdN h11 h10 h12 (C+1)
    simpa [test,Prog.Preserves,Prim.writes,h9] using And.intro h ih

end Foundations.PKE.HeaderRoom
