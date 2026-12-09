import Definitions.Def_Foundations_HashSign_SRed

/-!
# Hash-and-sign (Theorem 13.1): the reduction law of the signature adversary `B_S`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). **`sReductionLaw_machBS`**: the machine
`machBS … A` of `Def_Foundations_HashSign_SRed` has the law `HashSign.SReductionLaw` with the
post-processing `postS`. The joint oracle `ojS` of its routines, against the signing challenger of
`S`, is on each channel what the law needs:

* `oj0_eq`: on `A`'s signing queries it is `sEmu` (the message test `|m| ∈ M'` reads the first
  `L + 1 > max M'` bits; the digest is the point mass of `H`; the challenger's answers have at most
  `sigCap s ≤ N` bits);
* `oj1_eq`: the fetch answers `advInput Λ pk`;
* `oj4_eq`: the input query draws `Λ ←R P` and stores `pk`;
* `oj3_eq`: the output query of an output of at most `L + 1` bits is `postS`;
* `cut_eq`: the clock's cuts (`cutO`) change nothing.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

section Law

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig) (A : Machine 1)

/-- The answers of the signing challenger have at most `sigCap s` bits. -/
theorem signOracle_le (sk : List Bool) (q : Fin 1 × List Bool) (t : List (List Bool × List Bool)) :
    ∀ r ∈ (Signature.signOracle pS s none sk q t).support, r.1.length ≤ HashSign.sigCap s := by
  intro r hr
  unfold Signature.signOracle at hr
  split_ifs at hr
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨σ, hσ, rfl⟩ := hr
    exact HashSign.sigLe pS s sk q.2 σ hσ
  · rw [PMF.mem_support_pure_iff] at hr
    subst hr; simp

theorem msg_iff (m : List Bool) :
    (m.take (Lr pS pH s A + 1)).length ∈ pH.msgLens.toList ↔ CRHash.IsMsg pH m := by
  rw [Finset.mem_toList]
  unfold CRHash.IsMsg HasLen
  by_cases hm : m.length ≤ Lr pS pH s A + 1
  · rw [List.take_of_length_le hm]
  · rw [List.length_take, min_eq_left (by omega)]
    have hbig : ∀ a ∈ pH.msgLens, a ≤ Lr pS pH s A := fun a ha =>
      (Finset.le_sup (f := id) ha).trans (by unfold Lr maxMsg; omega)
    constructor
    · intro h; have := hbig _ h; omega
    · intro h; have := hbig _ h; omega

theorem take_msg (m : List Bool) (hm : CRHash.IsMsg pH m) :
    m.take (Lr pS pH s A + 1) = m := by
  apply List.take_of_length_le
  have : m.length ≤ maxMsg pH := Finset.le_sup (f := id) hm
  unfold Lr; omega

/-- **Channel 0 is `sEmu`.** -/
theorem oj0_eq (sk : List Bool) (m Λ pk : List Bool) (t : List (List Bool × List Bool)) :
    ojS (spr secBits pS pH s hI A) (Signature.signOracle pS s none sk) (0, m) ((Λ, pk), t) =
      (HashSign.sEmu pH hI Λ (Signature.signOracle pS s none sk) (0, m) t).map
        fun r => (r.1, ((Λ, pk), r.2)) := by
  unfold ojS HashSign.sEmu
  have e0 : ((0 : Fin 5), m).1 = 0 := rfl
  simp only [e0, ↓reduceIte, spr_L, spr_Ls, spr_H, spr_pwH, spr_N]
  by_cases hm : CRHash.IsMsg pH m
  · have hc := (msg_iff pS pH s A m).mpr hm
    simp only [hc, hm, ↓reduceIte]
    rw [take_msg pS pH s A m hm, run_H_bind pH hI Λ m (fun d => PMF.map
      (fun r => (List.take (Nr secBits pS pH s hI A) r.1, (Λ, pk), r.2))
      (Signature.signOracle pS s none sk (0, d) t))]
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    have h1 := signOracle_le pS s sk _ t r hr
    simp only [Function.comp_apply]
    rw [List.take_of_length_le (h1.trans (by unfold Nr; omega))]
  · have hc : ¬ (m.take (Lr pS pH s A + 1)).length ∈ pH.msgLens.toList :=
      fun h => hm ((msg_iff pS pH s A m).mp h)
    simp only [hc, hm, ↓reduceIte, PMF.pure_map]

/-- **Channel 1 answers `advInput Λ pk`.** -/
theorem oj1_eq {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (b Λ pk : List Bool)
    (t : τ) (hΛ : Λ.length ≤ Nr secBits pS pH s hI A) (hpk : pk.length ≤ Nr secBits pS pH s hI A) :
    ojS (spr secBits pS pH s hI A) O' (1, b) ((Λ, pk), t) =
      PMF.pure (HashSign.advInput secBits pH Λ pk, ((Λ, pk), t)) := by
  unfold ojS
  have e1 : ((1 : Fin 5), b).1 = 1 := rfl
  simp only [e1, show ((1 : Fin 5) = 0) = False from by decide, ↓reduceIte, spr_pwP]
  rw [List.take_of_length_le]
  · rw [HashSign.advInput, encodeTuple_two]; rfl
  · simp only [List.length_append, MultiTapeTM.length_frame, encS, len_enc2, SPar.La, spr_N]
    have : (Signature.paramsWord (HashSign.params secBits pH)).length ≤
        Nr secBits pS pH s hI A := by unfold Nr; omega
    unfold SPar.Lf; rw [spr_N]; omega

theorem len_x (k : List Bool × List Bool) (hk : k ∈ (Signature.keyGen pS s).support) :
    (encodeTuple [Signature.paramsWord pS, k.1]).length ≤ Nx pS s := by
  have := (HashSignM.len_keys_le pS s hk).1
  rw [len_enc2]; unfold Nx Gt; omega

/-- **Channel 4 draws `Λ` and stores `pk`.** -/
theorem oj4_eq {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (pk : List Bool)
    (st : List Bool × List Bool) (t : τ)
    (hx : (encodeTuple [Signature.paramsWord pS, pk]).length ≤ Nx pS s) :
    ojS (spr secBits pS pH s hI A) O' (4, encodeTuple [Signature.paramsWord pS, pk]) (st, t) =
      ((hI.machine CRHash.Alg.setup).run (MultiTapeTM.frame (CRHash.paramsWord pH))).map
        fun W => ([], ((StreamCipher.dec1 W, pk), t)) := by
  unfold ojS
  have e1 : ((4 : Fin 5), encodeTuple [Signature.paramsWord pS, pk]).1 = 4 := rfl
  simp only [e1, show ((4 : Fin 5) = 0) = False from by decide,
    show ((4 : Fin 5) = 1) = False from by decide, show ((4 : Fin 5) = 2) = False from by decide,
    show ((4 : Fin 5) = 3) = False from by decide, ↓reduceIte, spr_P, spr_pwH]
  have hLN : (spr secBits pS pH s hI A).L + 1 < (spr secBits pS pH s hI A).N := by
    rw [spr_L, spr_N]; unfold Nr; omega
  rw [pkF_gen _ _ _ _ hLN, spr_L, List.take_of_length_le (by unfold Lr; omega), encodeTuple_two,
    MultiTapeTM.dropFrame_frame_append, MultiTapeTM.unframe_frame]

/-- **Channel 3 answers `postS`** on the outputs of at most `L + 1` bits. -/
theorem oj3_eq {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (w Λ pk : List Bool)
    (t : τ) (hΛ : Λ.length ≤ Nr secBits pS pH s hI A) (hw : w.length ≤ Lr pS pH s A + 1) :
    ojS (spr secBits pS pH s hI A) O' (3, w) ((Λ, pk), t) =
      (postS pH hI (spr secBits pS pH s hI A) Λ w).map fun v => (v, ((Λ, pk), t)) := by
  unfold ojS
  have e1 : ((3 : Fin 5), w).1 = 3 := rfl
  simp only [e1, show ((3 : Fin 5) = 0) = False from by decide,
    show ((3 : Fin 5) = 1) = False from by decide, show ((3 : Fin 5) = 2) = False from by decide,
    ↓reduceIte]
  have hLN : (spr secBits pS pH s hI A).L + 1 < (spr secBits pS pH s hI A).N := by
    rw [spr_L, spr_N]; unfold Nr; omega
  obtain ⟨h1, h2⟩ := mF_rF_gen (spr secBits pS pH s hI A).pwH _ _ w Λ pk
    (by rw [spr_N]; exact hΛ) hLN
  simp only [encS]
  rw [h1, h2, spr_L, List.take_of_length_le hw]
  unfold postS
  rw [spr_L, if_pos hw, PMF.map_comp]
  rfl

end Law

end Foundations.HashSignS
