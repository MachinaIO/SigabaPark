import Definitions.Def_Foundations_Impl_CarterWegman
import Definitions.Def_Foundations_Impl_PolyUHF
import SigabaNeoStd.Machines.Inline.Routine
import SigabaNeoStd.Machines.Inline.OfPTMOps

/-!
# `H_xpoly` as an `ε`-DUF, and the Carter–Wegman MAC with it

Boneh–Shoup (v0.6), Lemma 7.8 (p. 269): `H_xpoly(k, m) = k · H_poly(k, m)` over
`(Z_p, Z_p^{≤ℓ}, Z_p)` is an `(ℓ + 1)/p`-DUF; Section 7.4.1 (p. 273): using Carter–Wegman with a
polynomial DUF requires the digest space of the hash to be the output space of the PRF.

This file proves the DUF bounds for the implementation of `H'_xpoly` of
`Def_Foundations_Impl_PolyUHF` (the machine `PolyUHF.hashMachine true`, keys `k₁ ++ k₂` of `2K`
bits, digests the canonical `K`-bit word of `x₁ · H_poly(x₁, m) + x₂ ∈ Z_q`, `q = 2^K − 1` a
Mersenne prime): the summand `x₂` cancels in every difference, so `H'_xpoly` is the book's
`H_xpoly` for differences.

* `epsDUF_zq` (**Lemma 7.8**): with digests read in `Z_q` (`modulus = q`),
  `ε = (ℓ + 2)/2^K`. The book's `(ℓ + 1)/q` is for keys uniform in `Z_q`; here the key `x₁` is the
  residue of a uniform `K`-bit word, and the residue `0` has two words (`card_decM_le`), which
  costs one more key.
* `epsDUF_z2` (**Section 7.4.1**): with digests read in `Z_{2^K}` (`modulus = 2^K`, the output
  space of a PRF with `K`-bit outputs, as `Def_Foundations_Impl_CarterWegman` requires),
  `ε = (2ℓ + 3)/2^K`. A difference `δ ∈ Z_{2^K}` of two canonical words of residues
  `y₀, y₁ < q` determines `y₁ − y₀ ∈ Z_q` up to two values, `δ` and `δ − 1` (`diff_cases`: the
  integer `y₁ − y₀ ∈ (−q, q)` is `δ` or `δ − 2^K`, and `2^K ≡ 1 (mod q)`), hence the factor `2`.
* `isResidueWord_zq`, `isResidueWord_z2`, `digestCanonical_of_hash`: the digests are canonical
  words of `Z_q` and of `Z_{2^K}`.
* `dufImpl p L`: the machine of `H'_xpoly` with the clock for the DUF parameter word of `p`;
  `hash_dufImpl`: `H(k, m)` is the point mass at `pufW K k m`; `cost_dufImpl`: its cost is
  exactly `dufN p L`; `zqSubmission`, `z2Submission`: submissions without premises, with
  `zq_spec`, `z2_spec` (their `Spec`).
* `hash_pure`, `eval_pure`: every implementation of a deterministic algorithm (`H`, `F`) runs to
  a point mass, so the determinism hypotheses of `Def_Foundations_Impl_CarterWegman` hold for
  every implementation (`hashDet`).
* `secure_of_reduction'`: Theorem 7.9 without the determinism hypotheses; `secure_poly`: the
  Carter–Wegman MAC with `H'_xpoly` over `Z_{2^K}` and any secure PRF with `K`-bit outputs is a
  secure MAC with `λ` bits when `2^(λ + 2) (2ℓ + 3) ≤ 2^K` (and the conditions of Theorem 7.9).
-/

namespace Foundations.CarterWegmanPoly

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open Turing MultiTapeMachine
open Foundations.PolyHash (msgLens pufW msgRes horner)

/-! ### Deterministic algorithms run to point masses -/

/-- A machine whose transitions ignore the coin runs to a point mass, from every configuration. -/
theorem det_runWith_pure {k : ℕ} {S : Type} {input : List Bool}
    (M : MultiTapePTM k Bool S (Fin 0))
    (hM : ∀ q a w o, M.tr q a w o true = M.tr q a w o false)
    (oracle : Fin 0 × List Bool → StateT Unit PMF (List Bool)) :
    ∀ (n : ℕ) (cfg : Config k Bool S (Fin 0) input),
      ∃ c', ProbOracleComp.runWith oracle (M.runOracleConfigFrom n cfg) () =
        PMF.pure (c', ()) := by
  intro n
  induction n with
  | zero => intro cfg; exact ⟨cfg, law_zero M oracle cfg ()⟩
  | succ n ih =>
    intro cfg
    rcases hq : cfg.tapes.state with _ | q
    · exact ⟨cfg, law_halted M oracle _ cfg () hq⟩
    · rw [law_succ_live M oracle n cfg () hq]
      have hc : (fun bit => stepLaw M oracle n cfg ()
          (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit)) =
          fun _ => stepLaw M oracle n cfg ()
            (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false) := by
        funext bit
        cases bit
        · rfl
        · rw [hM]
      rw [hc, PMF.bind_const]
      cases M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
      | step action symbol move => exact ih _
      | query op next => exact op.elim0

/-- A deterministic machine without oracles runs to a point mass. -/
theorem run_pure (A : Machine) (hdet : A.Deterministic) (w : List Bool) :
    ∃ y, A.run w = PMF.pure y := by
  let O : Fin 0 × List Bool → StateT Unit PMF (List Bool) := fun e => e.1.elim0
  obtain ⟨c, hc⟩ := det_runWith_pure A.machine hdet O A.time (A.machine.initialConfig w)
  refine ⟨c.tapes.output, ?_⟩
  rw [Machine.run_eq_runWith A O w (), Machine.runWith, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, hc]
  simp

/-- `H(k, m)` is a point mass, for every implementation. -/
theorem hash_pure (impl : Impl UHF.sig) (pw k m : List Bool) :
    ∃ y, UHF.hash impl pw k m = PMF.pure y := by
  obtain ⟨y, hy⟩ := run_pure (impl.machine UHF.Alg.hash)
    (impl.deterministic UHF.Alg.hash rfl) (encodeTuple (pw :: [k, m]))
  refine ⟨(decodeTuple (UHF.sig UHF.Alg.hash).outputs.length y).getD 0 [], ?_⟩
  unfold UHF.hash out1 Impl.run
  rw [hy]
  simp

/-- `F(k, x)` is a point mass, for every implementation. -/
theorem eval_pure (p : PRF.Params) (f : Impl PRF.sig) (k x : List Bool) :
    ∃ y, PRF.eval p f k x = PMF.pure y := by
  obtain ⟨y, hy⟩ := run_pure (f.machine PRF.Alg.eval)
    (f.deterministic PRF.Alg.eval rfl) (encodeTuple (PRF.paramsWord p :: [k, x]))
  refine ⟨(decodeTuple (PRF.sig PRF.Alg.eval).outputs.length y).getD 0 [], ?_⟩
  unfold PRF.eval PRF.evalWith out1 Impl.run
  rw [hy]
  simp

theorem hashDet (pH : UHF.DUFParams) (hImpl : Impl UHF.sig) : CarterWegman.HashDet pH hImpl :=
  fun k x => hash_pure hImpl _ k x

/-! ### Differences of canonical words -/

section Residues

variable {K : ℕ}

theorem two_le_pow (hK : 2 ≤ K) : 4 ≤ 2 ^ K := by
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK

theorem neZero_q (hK : 2 ≤ K) : NeZero (2 ^ K - 1) := ⟨by have := two_le_pow hK; omega⟩

/-- **A difference in `Z_{2^K}` of two canonical words of `Z_q`**: it determines the difference
in `Z_q` up to two values. -/
theorem diff_cases (hK : 2 ≤ K) (y₀ y₁ : ZMod (2 ^ K - 1)) (δ : ZMod (2 ^ K))
    (h : dec K (encM K y₁) - dec K (encM K y₀) = δ) :
    y₁ - y₀ = (δ.val : ZMod (2 ^ K - 1)) ∨ y₁ - y₀ = (δ.val : ZMod (2 ^ K - 1)) - 1 := by
  have := neZero_q hK
  have h4 := two_le_pow hK
  rw [encM, encM, dec_toBits, dec_toBits] at h
  have ha : y₀.val < 2 ^ K - 1 := ZMod.val_lt y₀
  have hb : y₁.val < 2 ^ K - 1 := ZMod.val_lt y₁
  have hd : δ.val < 2 ^ K := ZMod.val_lt δ
  have hcast : ((y₁.val : ℕ) : ZMod (2 ^ K)) = ((δ.val + y₀.val : ℕ) : ZMod (2 ^ K)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination h
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  rw [Nat.mod_eq_of_lt (by omega : y₁.val < 2 ^ K)] at hmod
  by_cases hlt : δ.val + y₀.val < 2 ^ K
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    left
    have := congrArg (fun n : ℕ => (n : ZMod (2 ^ K - 1))) hmod
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at this
    rw [this]; ring
  · have e : (δ.val + y₀.val) % 2 ^ K = δ.val + y₀.val - 2 ^ K := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at hmod
    right
    have e2 : y₁.val + 2 ^ K = δ.val + y₀.val := by omega
    have := congrArg (fun n : ℕ => (n : ZMod (2 ^ K - 1))) e2
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
      two_pow_eq_one_M] at this
    linear_combination this

theorem take_drop_pair (r₁ r₂ : Fin K → Bool) :
    (List.ofFn r₁ ++ List.ofFn r₂).take K = List.ofFn r₁ ∧
      (List.ofFn r₁ ++ List.ofFn r₂).drop K = List.ofFn r₂ := by
  constructor
  · rw [List.take_append_of_le_length (by simp)]; exact List.take_of_length_le (by simp)
  · rw [List.drop_append_of_le_length (by simp)]; simp

/-- Counting keys of `2K` bits whose condition reads only the first half. -/
theorem card_first_half (P : ZMod (2 ^ K - 1) → Prop) [DecidablePred P]
    [NeZero (2 ^ K - 1)] (Q : List Bool → Prop) [DecidablePred Q]
    (hQ : ∀ r₁ r₂ : Fin K → Bool, Q (List.ofFn r₁ ++ List.ofFn r₂) → P (decM K (List.ofFn r₁))) :
    (Finset.univ.filter fun r : Fin (2 * K) → Bool => Q (List.ofFn r)).card ≤
      2 ^ K * ((Finset.univ.filter P).card + 1) := by
  calc (Finset.univ.filter fun r : Fin (2 * K) → Bool => Q (List.ofFn r)).card
      = (Finset.univ.filter fun rr : (Fin K → Bool) × (Fin K → Bool) =>
          Q (List.ofFn rr.1 ++ List.ofFn rr.2)).card := by
        refine (Finset.card_equiv (PolyHash.pairEquiv K) fun rr => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PolyHash.ofFn_pairEquiv]
    _ ≤ ((Finset.univ.filter fun r₁ : Fin K → Bool => P (decM K (List.ofFn r₁))) ×ˢ
          (Finset.univ : Finset (Fin K → Bool))).card := by
        refine Finset.card_le_card fun rr hrr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrr
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hQ rr.1 rr.2 hrr
    _ = (Finset.univ.filter fun r₁ : Fin K → Bool => P (decM K (List.ofFn r₁))).card * 2 ^ K := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
    _ ≤ ((Finset.univ.filter P).card + 1) * 2 ^ K :=
        Nat.mul_le_mul_right _ (PolyHash.card_decM_le P)
    _ = 2 ^ K * ((Finset.univ.filter P).card + 1) := mul_comm _ _

/-- The difference of two digests of `H'_xpoly`: `x₂` cancels. -/
theorem pufW_diff (r₁ r₂ : Fin K → Bool) (m₀ m₁ : List Bool) :
    pufW K (List.ofFn r₁ ++ List.ofFn r₂) m₁ = encM K (decM K (List.ofFn r₁) *
        horner (decM K (List.ofFn r₁)) (msgRes K m₁) + decM K (List.ofFn r₂)) ∧
      pufW K (List.ofFn r₁ ++ List.ofFn r₂) m₀ = encM K (decM K (List.ofFn r₁) *
        horner (decM K (List.ofFn r₁)) (msgRes K m₀) + decM K (List.ofFn r₂)) := by
  obtain ⟨ht, hd⟩ := take_drop_pair r₁ r₂
  simp only [pufW, ht, hd, and_self]

/-- **Lemma 7.8 on words, in `Z_q`**: for distinct messages and every `δ ∈ Z_q`, the difference of
the digests is `δ` for at most `2^K (ℓ + 2)` of the `2^{2K}` keys. -/
theorem card_diff_zq_le [Fact (2 ^ K - 1).Prime] (hK : 2 ≤ K) {ℓ : ℕ} {m₀ m₁ : List Bool}
    (h₀ : UHF.IsMsg (msgLens K ℓ) m₀) (h₁ : UHF.IsMsg (msgLens K ℓ) m₁) (hne : m₀ ≠ m₁)
    (δ : ZMod (2 ^ K - 1)) :
    (Finset.univ.filter fun r : Fin (2 * K) → Bool =>
      decM K (pufW K (List.ofFn r) m₁) - decM K (pufW K (List.ofFn r) m₀) = δ).card ≤
      2 ^ K * (ℓ + 2) := by
  have := neZero_q hK
  have hres : msgRes K m₀ ≠ msgRes K m₁ := fun h => hne (PolyHash.msgRes_injective hK h₀ h₁ h)
  have hb := PolyHash.card_xpoly_diff_le hres (PolyHash.length_msgRes hK h₀)
    (PolyHash.length_msgRes hK h₁) δ
  have hQ : ∀ r₁ r₂ : Fin K → Bool,
      decM K (pufW K (List.ofFn r₁ ++ List.ofFn r₂) m₁) -
        decM K (pufW K (List.ofFn r₁ ++ List.ofFn r₂) m₀) = δ →
      decM K (List.ofFn r₁) * horner (decM K (List.ofFn r₁)) (msgRes K m₁) -
        decM K (List.ofFn r₁) * horner (decM K (List.ofFn r₁)) (msgRes K m₀) = δ := by
    intro r₁ r₂ hQ
    obtain ⟨e₁, e₀⟩ := pufW_diff r₁ r₂ m₀ m₁
    rw [e₁, e₀, decM_encM (by omega), decM_encM (by omega)] at hQ
    linear_combination hQ
  have key := card_first_half (K := K)
    (fun y => y * horner y (msgRes K m₁) - y * horner y (msgRes K m₀) = δ)
    (fun w => decM K (pufW K w m₁) - decM K (pufW K w m₀) = δ) hQ
  exact key.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hb))

/-- **Section 7.4.1 on words, in `Z_{2^K}`**: for distinct messages and every `δ ∈ Z_{2^K}`, the
difference of the digest words read in `Z_{2^K}` is `δ` for at most `2^K (2ℓ + 3)` of the
`2^{2K}` keys. -/
theorem card_diff_z2_le [Fact (2 ^ K - 1).Prime] (hK : 2 ≤ K) {ℓ : ℕ} {m₀ m₁ : List Bool}
    (h₀ : UHF.IsMsg (msgLens K ℓ) m₀) (h₁ : UHF.IsMsg (msgLens K ℓ) m₁) (hne : m₀ ≠ m₁)
    (δ : ZMod (2 ^ K)) :
    (Finset.univ.filter fun r : Fin (2 * K) → Bool =>
      dec K (pufW K (List.ofFn r) m₁) - dec K (pufW K (List.ofFn r) m₀) = δ).card ≤
      2 ^ K * (2 * ℓ + 3) := by
  have := neZero_q hK
  have hres : msgRes K m₀ ≠ msgRes K m₁ := fun h => hne (PolyHash.msgRes_injective hK h₀ h₁ h)
  set c₁ : ZMod (2 ^ K - 1) := (δ.val : ZMod (2 ^ K - 1))
  set D : ZMod (2 ^ K - 1) → ZMod (2 ^ K - 1) :=
    fun y => y * horner y (msgRes K m₁) - y * horner y (msgRes K m₀)
  have hb₁ := PolyHash.card_xpoly_diff_le hres (PolyHash.length_msgRes hK h₀)
    (PolyHash.length_msgRes hK h₁) c₁
  have hb₂ := PolyHash.card_xpoly_diff_le hres (PolyHash.length_msgRes hK h₀)
    (PolyHash.length_msgRes hK h₁) (c₁ - 1)
  have hP : (Finset.univ.filter fun y => D y = c₁ ∨ D y = c₁ - 1).card ≤ 2 * ℓ + 2 := by
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    have e1 : (Finset.univ.filter fun y => D y = c₁) =
        (Finset.univ.filter fun y => y * horner y (msgRes K m₁) - y * horner y (msgRes K m₀) = c₁) :=
      rfl
    have e2 : (Finset.univ.filter fun y => D y = c₁ - 1) =
        (Finset.univ.filter fun y =>
          y * horner y (msgRes K m₁) - y * horner y (msgRes K m₀) = c₁ - 1) := rfl
    rw [e1, e2]
    omega
  have hQ : ∀ r₁ r₂ : Fin K → Bool,
      dec K (pufW K (List.ofFn r₁ ++ List.ofFn r₂) m₁) -
        dec K (pufW K (List.ofFn r₁ ++ List.ofFn r₂) m₀) = δ →
      D (decM K (List.ofFn r₁)) = c₁ ∨ D (decM K (List.ofFn r₁)) = c₁ - 1 := by
    intro r₁ r₂ hQ
    obtain ⟨e₁, e₀⟩ := pufW_diff r₁ r₂ m₀ m₁
    rw [e₁, e₀] at hQ
    rcases diff_cases hK _ _ δ hQ with h | h
    · left; simp only [D]; linear_combination h
    · right; simp only [D]; linear_combination h
  have key := card_first_half (K := K) (fun y => D y = c₁ ∨ D y = c₁ - 1)
    (fun w => dec K (pufW K w m₁) - dec K (pufW K w m₀) = δ) hQ
  exact key.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hP))

end Residues

/-! ### The propositions -/

section Props

variable {K : ℕ}

theorem size_two_pow_sub_one (hK : 1 ≤ K) : (2 ^ K - 1).size = K := by
  apply le_antisymm
  · rw [Nat.size_le]; have := Nat.one_le_two_pow (n := K); omega
  · have : K - 1 < (2 ^ K - 1).size := by
      rw [Nat.lt_size]
      have h1 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 := Nat.one_le_two_pow (n := K - 1)
      omega
    omega

theorem size_two_pow_sub_two (hK : 2 ≤ K) : (2 ^ K - 1 - 1).size = K := by
  apply le_antisymm
  · rw [Nat.size_le]; have := Nat.one_le_two_pow (n := K); omega
  · have : K - 1 < (2 ^ K - 1 - 1).size := by
      rw [Nat.lt_size]
      have h1 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 : 2 ≤ 2 ^ (K - 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega

theorem wordVal_encM (x : ZMod (2 ^ K - 1)) : UHF.wordVal (encM K x) = x.val % 2 ^ K := by
  rw [CarterWegman.wordVal_eq_val, encM, val_toBits]

/-- The digests of `H'_xpoly` are canonical words of `Z_q`. -/
theorem isResidueWord_zq (hK : 2 ≤ K) (k m : List Bool) :
    UHF.IsResidueWord (2 ^ K - 1) (pufW K k m) := by
  have := neZero_q hK
  refine ⟨by rw [pufW, length_encM, UHF.residueWidth, size_two_pow_sub_two hK], ?_⟩
  rw [pufW, wordVal_encM]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt _)

/-- The digests of `H'_xpoly` are canonical words of `Z_{2^K}`. -/
theorem isResidueWord_z2 (hK : 2 ≤ K) (k m : List Bool) :
    UHF.IsResidueWord (2 ^ K) (pufW K k m) := by
  refine ⟨by rw [pufW, length_encM, UHF.residueWidth, size_two_pow_sub_one (by omega)], ?_⟩
  rw [pufW, wordVal_encM]
  exact Nat.mod_lt _ (by positivity)

/-- The canonical digests, for every implementation whose `H` is the point mass at `pufW`. -/
theorem digestCanonical_of_hash (p : UHF.DUFParams) (hKey : p.keyLen = 2 * K) (ℓ : ℕ)
    (hlens : p.msgLens = msgLens K ℓ) (impl : Impl UHF.sig)
    (hH : ∀ k m, k.length = 2 * K → UHF.IsMsg (msgLens K ℓ) m →
      UHF.hash impl (UHF.dufParamsWord p) k m = PMF.pure (pufW K k m))
    (hR : ∀ k m, UHF.IsResidueWord p.modulus (pufW K k m)) :
    UHF.DigestCanonical p impl := by
  intro k m hk hm
  rw [hlens] at hm
  rw [hH k m (hk.trans hKey) hm]
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply, if_pos (show pufW K k m ∈ {t | UHF.IsResidueWord p.modulus t}
    from hR k m)]
  rfl

/-- **`H'_xpoly` is an `ε`-DUF over `Z_q`** with `ε = (ℓ + 2)/2^K` (Lemma 7.8). -/
theorem epsDUF_zq [Fact (2 ^ K - 1).Prime] (hK : 2 ≤ K) (ℓ : ℕ) (kl : ℕ) (lens : Finset ℕ)
    (eps : ℚ) (hkey : kl = 2 * K) (hlens : lens = msgLens K ℓ) (heps : eps = ((ℓ : ℚ) + 2) / 2 ^ K)
    (impl : Impl UHF.sig)
    (hH : ∀ k m, k.length = 2 * K → UHF.IsMsg (msgLens K ℓ) m →
      UHF.hash impl (UHF.dufParamsWord ⟨kl, lens, 2 ^ K - 1, eps⟩) k m = PMF.pure (pufW K k m)) :
    UHF.EpsDUF ⟨kl, lens, 2 ^ K - 1, eps⟩ impl := by
  subst hkey hlens heps
  intro m₀ m₁ h₀ h₁ hne δ
  have hlaw : UHF.differenceLaw ⟨2 * K, msgLens K ℓ, 2 ^ K - 1, ((ℓ : ℚ) + 2) / 2 ^ K⟩ impl m₀ m₁ δ =
      (uniformWord (2 * K)).map fun k =>
        decide (decM K (pufW K k m₁) - decM K (pufW K k m₀) = δ) := by
    rw [UHF.differenceLaw, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk' := Cslib.BitString.length_of_mem_support_uniformList hk
    rw [hH k m₀ hk' h₀, hH k m₁ hk' h₁, PMF.pure_bind, PMF.pure_map]
    show PMF.pure (decide (UHF.digest (2 ^ K - 1) _ - UHF.digest (2 ^ K - 1) _ = δ)) = _
    simp only [UHF.digest, CarterWegman.wordVal_eq_val]
    rfl
  rw [hlaw]
  refine (PolyHash.prob_map_uniform_le (2 * K) _ (2 ^ K * (ℓ + 2)) ?_).trans (le_of_eq ?_)
  · refine le_trans (Finset.card_le_card fun r hr => ?_) (card_diff_zq_le hK h₀ h₁ hne δ)
    simpa using hr
  · push_cast
    rw [pow_mul, show ((2 : ℝ) ^ 2) ^ K = 2 ^ K * 2 ^ K by rw [← mul_pow]; norm_num]
    field_simp

/-- **`H'_xpoly` is an `ε`-DUF over `Z_{2^K}`** with `ε = (2ℓ + 3)/2^K` (Section 7.4.1). -/
theorem epsDUF_z2 [Fact (2 ^ K - 1).Prime] (hK : 2 ≤ K) (ℓ : ℕ) (kl : ℕ) (lens : Finset ℕ)
    (eps : ℚ) (hkey : kl = 2 * K) (hlens : lens = msgLens K ℓ)
    (heps : eps = (2 * (ℓ : ℚ) + 3) / 2 ^ K) (impl : Impl UHF.sig)
    (hH : ∀ k m, k.length = 2 * K → UHF.IsMsg (msgLens K ℓ) m →
      UHF.hash impl (UHF.dufParamsWord ⟨kl, lens, 2 ^ K, eps⟩) k m = PMF.pure (pufW K k m)) :
    UHF.EpsDUF ⟨kl, lens, 2 ^ K, eps⟩ impl := by
  subst hkey hlens heps
  intro m₀ m₁ h₀ h₁ hne δ
  have hlaw : UHF.differenceLaw ⟨2 * K, msgLens K ℓ, 2 ^ K, (2 * (ℓ : ℚ) + 3) / 2 ^ K⟩ impl
      m₀ m₁ δ = (uniformWord (2 * K)).map fun k =>
        decide (dec K (pufW K k m₁) - dec K (pufW K k m₀) = δ) := by
    rw [UHF.differenceLaw, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk' := Cslib.BitString.length_of_mem_support_uniformList hk
    rw [hH k m₀ hk' h₀, hH k m₁ hk' h₁, PMF.pure_bind, PMF.pure_map]
    show PMF.pure (decide (UHF.digest (2 ^ K) _ - UHF.digest (2 ^ K) _ = δ)) = _
    rw [CarterWegman.digest_eq_dec, CarterWegman.digest_eq_dec]
    rfl
  rw [hlaw]
  refine (PolyHash.prob_map_uniform_le (2 * K) _ (2 ^ K * (2 * ℓ + 3)) ?_).trans (le_of_eq ?_)
  · refine le_trans (Finset.card_le_card fun r hr => ?_) (card_diff_z2_le hK h₀ h₁ hne δ)
    simpa using hr
  · push_cast
    rw [pow_mul, show ((2 : ℝ) ^ 2) ^ K = 2 ^ K * 2 ^ K by rw [← mul_pow]; norm_num]
    field_simp

end Props

/-! ### The implementation -/

section Impl

/-- The longest input `encodeTuple [pw, k, m]` at the DUF parameters `p`, messages of at most `L`
bits. -/
def dufInLen (p : UHF.DUFParams) (L : ℕ) : ℕ :=
  2 * (UHF.dufParamsWord p).length + 2 * p.keyLen + 2 * L + 3

/-- The implementation of `H'_xpoly` at the DUF parameters `p`: `H` is
`PolyUHF.hashMachine true (dufInLen p L)` (the machine of `Def_Foundations_Impl_PolyUHF`, which
drops the parameter word, with the clock for `p`'s parameter word). -/
noncomputable def dufImpl (p : UHF.DUFParams) (L : ℕ) : Impl UHF.sig where
  machine _ := PolyUHF.hashMachine true (dufInLen p L)
  deterministic _ _ := PolyUHF.hashMachine_deterministic true _

/-- **`H(k, m)` of `dufImpl`** is the point mass at `pufW K k m` on keys of `2K` bits and
messages. -/
theorem hash_dufImpl (K ℓ : ℕ) (hK : 2 ≤ K) (p : UHF.DUFParams) (hkey : p.keyLen = 2 * K)
    (k m : List Bool) (hk : k.length = 2 * K) (hm : UHF.IsMsg (msgLens K ℓ) m) :
    UHF.hash (dufImpl p (ℓ * (K - 1))) (UHF.dufParamsWord p) k m = PMF.pure (pufW K k m) := by
  obtain ⟨v, hv, hlen⟩ := (PolyHash.isMsg_iff hK m).mp hm
  have hx : (encodeTuple [UHF.dufParamsWord p, k, m]).length ≤ dufInLen p (ℓ * (K - 1)) := by
    rw [PolyUHF.length_input, dufInLen, hk, hkey, hlen]
    have := Nat.mul_le_mul_right (K - 1) hv
    omega
  simp only [UHF.hash, out1, Impl.run, dufImpl, PolyUHF.hashMachine_run _ _ _ hx, PMF.pure_map]
  rw [show (encodeTuple (UHF.dufParamsWord p :: [k, m])) = encodeTuple [UHF.dufParamsWord p, k, m]
    from rfl, PolyUHF.hashProg_run_puf K hK _ k m hk v hlen]
  congr 1
  rw [show (UHF.sig UHF.Alg.hash).outputs.length = [PolyHash.pufW K k m].length from rfl,
    decodeTuple_encodeTuple]
  rfl

/-- **The explicit cost bound** of `dufImpl p L`: the clock on the longest input plus the
description length. -/
def dufN (p : UHF.DUFParams) (L : ℕ) : ℕ := PolyUHF.clock true (dufInLen p L) + PolyUHF.descLenP true

theorem cost_dufImpl (p : UHF.DUFParams) (L : ℕ) : UHF.cost (dufImpl p L) = dufN p L := by
  have e : UHF.cost (dufImpl p L) = (PolyUHF.hashMachine true (dufInLen p L)).cost := by
    simp only [UHF.cost, dufImpl, Machine.cost]
  rw [e, PolyUHF.hashMachine, Kit.cost_machineC]
  rfl

/-- The DUF parameters of `H'_xpoly` over `Z_q` (Lemma 7.8): keys of `2K` bits, messages of
`v (K − 1)` bits for `v ≤ ℓ`, modulus `q = 2^K − 1`, `ε = (ℓ + 2)/2^K`. -/
def zqParams (K ℓ : ℕ) : UHF.DUFParams :=
  ⟨2 * K, msgLens K ℓ, 2 ^ K - 1, ((ℓ : ℚ) + 2) / 2 ^ K⟩

/-- The DUF parameters of `H'_xpoly` over `Z_{2^K}` (Section 7.4.1): modulus `2^K`,
`ε = (2ℓ + 3)/2^K`. -/
def z2Params (K ℓ : ℕ) : UHF.DUFParams :=
  ⟨2 * K, msgLens K ℓ, 2 ^ K, (2 * (ℓ : ℚ) + 3) / 2 ^ K⟩

/-- `H'_xpoly` as an `ε`-DUF over `Z_q`: no premises, cost at most `dufN`. -/
noncomputable def zqSubmission (R : Registry) (K ℓ : ℕ) : Submission (EpsDUF (zqParams K ℓ)) R where
  impl := dufImpl (zqParams K ℓ) (ℓ * (K - 1))
  deps _ := []
  N := dufN (zqParams K ℓ) (ℓ * (K - 1))

/-- `H'_xpoly` as an `ε`-DUF over `Z_{2^K}`: no premises, cost at most `dufN`. -/
noncomputable def z2Submission (R : Registry) (K ℓ : ℕ) : Submission (EpsDUF (z2Params K ℓ)) R where
  impl := dufImpl (z2Params K ℓ) (ℓ * (K - 1))
  deps _ := []
  N := dufN (z2Params K ℓ) (ℓ * (K - 1))

/-- **`zqSubmission` meets its specification** (Lemma 7.8): canonical digests in `Z_q`, the
`(ℓ + 2)/2^K`-DUF bound, and the cost. -/
theorem zq_spec (R : Registry) (K ℓ : ℕ) (hp : (2 ^ K - 1).Prime) :
    Spec (EpsDUF (zqParams K ℓ)) R (zqSubmission R K ℓ) := by
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  have hH : ∀ k m, k.length = 2 * K → UHF.IsMsg (msgLens K ℓ) m →
      UHF.hash (dufImpl (zqParams K ℓ) (ℓ * (K - 1))) (UHF.dufParamsWord (zqParams K ℓ)) k m =
        PMF.pure (pufW K k m) := fun k m hk hm => hash_dufImpl K ℓ hK _ rfl k m hk hm
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  · show (if i = 0 then UHF.DigestCanonical (zqParams K ℓ) (dufImpl (zqParams K ℓ) (ℓ * (K - 1)))
      else UHF.EpsDUF (zqParams K ℓ) (dufImpl (zqParams K ℓ) (ℓ * (K - 1))))
    split_ifs
    · exact digestCanonical_of_hash _ rfl ℓ rfl _ hH fun k m => isResidueWord_zq hK k m
    · exact epsDUF_zq hK ℓ _ _ _ rfl rfl rfl _ hH
  · show UHF.cost (dufImpl (zqParams K ℓ) (ℓ * (K - 1))) ≤ dufN (zqParams K ℓ) (ℓ * (K - 1))
    rw [cost_dufImpl]

/-- **`z2Submission` meets its specification** (Section 7.4.1): canonical digests in `Z_{2^K}`,
the `(2ℓ + 3)/2^K`-DUF bound, and the cost. -/
theorem z2_spec (R : Registry) (K ℓ : ℕ) (hp : (2 ^ K - 1).Prime) :
    Spec (EpsDUF (z2Params K ℓ)) R (z2Submission R K ℓ) := by
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  have hH : ∀ k m, k.length = 2 * K → UHF.IsMsg (msgLens K ℓ) m →
      UHF.hash (dufImpl (z2Params K ℓ) (ℓ * (K - 1))) (UHF.dufParamsWord (z2Params K ℓ)) k m =
        PMF.pure (pufW K k m) := fun k m hk hm => hash_dufImpl K ℓ hK _ rfl k m hk hm
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  · show (if i = 0 then UHF.DigestCanonical (z2Params K ℓ) (dufImpl (z2Params K ℓ) (ℓ * (K - 1)))
      else UHF.EpsDUF (z2Params K ℓ) (dufImpl (z2Params K ℓ) (ℓ * (K - 1))))
    split_ifs
    · exact digestCanonical_of_hash _ rfl ℓ rfl _ hH fun k m => isResidueWord_z2 hK k m
    · exact epsDUF_z2 hK ℓ _ _ _ rfl rfl rfl _ hH
  · show UHF.cost (dufImpl (z2Params K ℓ) (ℓ * (K - 1))) ≤ dufN (z2Params K ℓ) (ℓ * (K - 1))
    rw [cost_dufImpl]

end Impl

/-! ### Theorem 7.9 for every implementation, and with `H'_xpoly` -/

section CW

open CarterWegman

/-- **Theorem 7.9 in bits, given the reduction**, for every hash and PRF implementation (their
algorithms are deterministic, `hash_pure`, `eval_pure`). -/
theorem secure_of_reduction' {pM : MAC.Params} {pF : PRF.Params} {hashKeyLen : ℕ} {eps : ℚ}
    {hImpl : Impl UHF.sig} {fImpl : Impl PRF.sig} {impl : Impl MAC.sig}
    (h : IsCWImpl pM (dufParams pM pF hashKeyLen eps) pF hImpl fImpl impl)
    (hkey : pM.keyLen = hashKeyLen + pF.keyLen) (hWF : PRF.WellFormed pF fImpl)
    (hDUF : UHF.EpsDUF (dufParams pM pF hashKeyLen eps) hImpl) (heps : 0 ≤ eps)
    (hSec : PRF.Secure pF fImpl) (C : ℕ)
    (hC : 2 ^ (2 * pM.secBits + 4) * C ≤ 2 ^ pF.secBits)
    (hε : 2 ^ (pM.secBits + 2) * eps ≤ 1) (hm : pM.secBits + 2 ≤ pF.outLen)
    (hn : 2 * pM.secBits + 1 ≤ pF.inLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw pM (dufParams pM pF hashKeyLen eps) pF hImpl A B ∧ B.cost ≤ C * A.cost) :
    MAC.Secure pM impl :=
  CarterWegman.secure_of_reduction h hkey hWF (eval_pure pF fImpl) (hashDet _ hImpl) hDUF heps
    hSec C hC hε hm hn hred

/-- The parameters of the Carter–Wegman MAC with `H'_xpoly` and a PRF over
`({0,1}^κ, {0,1}^n, {0,1}^K)`: keys `k₁ ++ k₂` of `2K + κ` bits, messages of `v (K − 1)` bits for
`v ≤ ℓ`. -/
def macParams (secBits K ℓ keyLen : ℕ) : MAC.Params :=
  { secBits := secBits, keyLen := 2 * K + keyLen, msgLens := msgLens K ℓ }

/-- The PRF's parameters: outputs of `K` bits. -/
def prfParams (secBits keyLen inLen K : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := keyLen, inLen := inLen, outLen := K }

/-- The DUF parameters of the instance: those of `z2Params K ℓ`. -/
theorem dufParams_eq (secBits secBits' K ℓ keyLen inLen : ℕ) :
    dufParams (macParams secBits K ℓ keyLen) (prfParams secBits' keyLen inLen K) (2 * K)
      ((2 * (ℓ : ℚ) + 3) / 2 ^ K) = z2Params K ℓ := rfl

/-- **The Carter–Wegman MAC with `H'_xpoly` (Theorem 7.9 with Section 7.4.1), given the
reduction.** For a Mersenne prime `q = 2^K − 1` and a well-formed PRF with `K`-bit outputs secure
with `λ'` bits, every implementation of `I_CW` with the hash `dufImpl` is a secure MAC with `λ`
bits as soon as the PRF adversaries of the reduction cost at most `C` times the MAC adversaries,
`2^(2λ + 4) · C ≤ 2^λ'`, `2^(λ + 2) (2ℓ + 3) ≤ 2^K`, `λ + 2 ≤ K` and `2λ + 1 ≤ n`. -/
theorem secure_poly (secBits secBits' K ℓ keyLen inLen : ℕ) (hp : (2 ^ K - 1).Prime)
    (fImpl : Impl PRF.sig) (impl : Impl MAC.sig)
    (h : IsCWImpl (macParams secBits K ℓ keyLen) (z2Params K ℓ)
      (prfParams secBits' keyLen inLen K) (dufImpl (z2Params K ℓ) (ℓ * (K - 1))) fImpl impl)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen inLen K) fImpl)
    (hSec : PRF.Secure (prfParams secBits' keyLen inLen K) fImpl) (C : ℕ)
    (hC : 2 ^ (2 * secBits + 4) * C ≤ 2 ^ secBits')
    (hε : 2 ^ (secBits + 2) * (2 * ℓ + 3) ≤ 2 ^ K) (hm : secBits + 2 ≤ K)
    (hn : 2 * secBits + 1 ≤ inLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw (macParams secBits K ℓ keyLen) (z2Params K ℓ) (prfParams secBits' keyLen inLen K)
        (dufImpl (z2Params K ℓ) (ℓ * (K - 1))) A B ∧ B.cost ≤ C * A.cost) :
    MAC.Secure (macParams secBits K ℓ keyLen) impl := by
  have : Fact (2 ^ K - 1).Prime := ⟨hp⟩
  have hK := PolyUHF.two_le_of_prime hp
  have hDUF : UHF.EpsDUF (z2Params K ℓ) (dufImpl (z2Params K ℓ) (ℓ * (K - 1))) :=
    epsDUF_z2 hK ℓ _ _ _ rfl rfl rfl _ fun k m hk hm => hash_dufImpl K ℓ hK _ rfl k m hk hm
  rw [← dufParams_eq secBits secBits' K ℓ keyLen inLen] at h hDUF hred
  refine secure_of_reduction' h rfl hWF hDUF (by positivity) hSec C hC ?_ hm hn hred
  have hpos : (0 : ℚ) < 2 ^ K := by positivity
  have : ((2 ^ (secBits + 2) * (2 * ℓ + 3) : ℕ) : ℚ) ≤ ((2 ^ K : ℕ) : ℚ) := by exact_mod_cast hε
  push_cast at this
  show (2 : ℚ) ^ (secBits + 2) * ((2 * (ℓ : ℚ) + 3) / 2 ^ K) ≤ 1
  rw [mul_div_assoc', div_le_one hpos]
  exact this

end CW

end Foundations.CarterWegmanPoly
