import Definitions.Def_Foundations_CW_Adder
import Definitions.Def_Foundations_HashAuthGame

/-! # Realizing the additive offset of Lemma 7.11 on fair-bit keys
A uniform n-bit mask corresponds bijectively to a residue modulo 2^n. The tape
program reads a framed digest and mask and returns the canonical n-bit sum. -/
namespace Foundations.HashOffsetTape
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM CarterWegman
abbrev W := List Bool

noncomputable def equiv (n : ℕ) : (Fin n → Bool) ≃ ZMod (2^n) where
  toFun f := dec n (PRF.funWord f)
  invFun z := PRF.wordFun n (wordOf n z)
  left_inv f := by
    change PRF.wordFun n (wordOf n (dec n (PRF.funWord f))) = f
    rw [wordOf_dec (by simp [PRF.funWord]),PRF.wordFun_funWord]
  right_inv z := by
    change dec n (PRF.funWord (PRF.wordFun n (wordOf n z))) = z
    have conv (w : W) (l : ℕ) (hl : w.length = l) : PRF.funWord (PRF.wordFun l w) = w := by
      subst l; exact PRF.funWord_wordFun w
    have h : PRF.funWord (PRF.wordFun n (wordOf n z)) = wordOf n z := by
      exact conv _ _ (length_wordOf ..)
    rw [h,dec_wordOf]

theorem uniform_residue (n : ℕ) : (uniformWord n).map (dec n) =
    Probability.PMF.uniformOfFintype (ZMod (2^n)) := by
  unfold uniformWord BitString.uniformList
  rw [PMF.map_comp]
  exact Probability.PMF.uniformOfFintype_map_equiv (equiv n)

def program (n N : ℕ) : Prog 42 :=
  rdL 0 39 (N+1) [24,25] ⨾ CWA.addP n ⨾ .prim (.copy 41 26)

theorem shape (n N : ℕ) : (program n N).LoopFree ∧ (program n N).CoinFree :=
  ⟨⟨lf_rdL ..,CWA.lf_addP _,trivial⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq (CWA.cf_addP _) rfl)⟩

noncomputable def machine (n N : ℕ) := boundedM (program n N) (4*N+4)

theorem run_mask (n N : ℕ) (h y : W) (hh : h.length ≤ N) (hy : y.length ≤ N) :
    (machine n N).run (encodeTuple [h,y]) = PMF.pure (addTag n h y) := by
  have ht : (encodeTuple [h,y]).length ≤ 4*N+4+1 := by simp [GGM.length_encodeTuple']; omega
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le ht,program,run_seq,
    run_rdL_input [24,25] (by unfold Reserved; decide) (N+1) [h,y] rfl
      (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> omega)
      _ (by simp [inputStore]) (by simp [inputStore])
      (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [inputStore])
      (by intro i hi h0; simp [inputStore,h0]),run_seq,CWA.run_addP _ _
        (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]),run_prim]
  simp [Prim.apply,ld,updApp]

def budget (n N : ℕ) := (GGMHM.KM + 6 * 3^42 * 65 * 241) * (64*(N+n+1))^2

theorem cost_le (n N : ℕ) : (machine n N).cost ≤ budget n N := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [program,pcount,pcount_rdL,CWA.pcount_addP]; omega

noncomputable def applyMask (n N : ℕ) (h y : W) : PMF (ZMod (2^n)) :=
  ((machine n N).run (encodeTuple [h,y])).map (dec n)

theorem apply_law (n N : ℕ) (h y : W) (hh : h.length ≤ N) (hy : y.length ≤ N) :
    applyMask n N h y = PMF.pure (dec n h + dec n y) := by
  rw [applyMask,run_mask _ _ _ _ hh hy,PMF.pure_map,dec_addTag]

end Foundations.HashOffsetTape
