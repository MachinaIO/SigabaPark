import Definitions.Def_Foundations_CramerShoup_MBase

/-!
# Arithmetic decryption law for Cramer–Shoup

The specification uses discrete logarithms to describe decryption. The equivalent
law here uses a bounded four-field parse, two subgroup tests, and products of
powers modulo the public modulus. It applies to every ciphertext word.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog

variable {C : CramerShoup.Comp}

def prodP (v w : List Bool) (a b : ℕ) : List Bool :=
  toBits C.P.width (((val v)^a % C.P.p) * (val w)^b % C.P.p)

theorem prodP_eq (hv : C.P.Valid) {v w : List Bool} (hvG : CramerShoup.InG C v)
    (hwG : CramerShoup.InG C w) (a b : ℕ) :
    prodP (C := C) v w a b =
      C.P.elt ((CramerShoup.dlogOf C v * a + CramerShoup.dlogOf C w * b) % C.P.q) := by
  have h1 := (elt_dlogOf hv hvG).1
  have h2 := (elt_dlogOf hv hwG).1
  have vval := val_elt hv (CramerShoup.dlogOf C v)
  have wval := val_elt hv (CramerShoup.dlogOf C w)
  rw [h1] at vval
  rw [h2] at wval
  rw [prodP, vval, wval, elt_eq_toBits, g_pow_mod_q hv]
  congr 1
  simp only [Nat.mod_mul_mod, ← Nat.pow_mod, pow_mul, pow_add]
  exact (Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow b)

theorem prodP_reduced_eq (hv : C.P.Valid) {v w : List Bool} (hvG : CramerShoup.InG C v)
    (hwG : CramerShoup.InG C w) (a b : ℕ) :
    prodP (C := C) v w (a%C.P.q) (b%C.P.q) = prodP (C := C) v w a b := by
  rw [prodP_eq hv hvG hwG, prodP_eq hv hvG hwG]
  congr 1
  exact ((Nat.ModEq.refl _).mul (Nat.mod_modEq _ _)).add
    ((Nat.ModEq.refl _).mul (Nat.mod_modEq _ _))

def validWord (v : List Bool) : Bool :=
  decide (val v < C.P.p) && decide ((val v % C.P.p)^C.P.q % C.P.p = 1)

theorem validWord_iff (hv : C.P.Valid) {v : List Bool} (hl : v.length = C.P.width) :
    validWord (C := C) v = true ↔ CramerShoup.InG C v := by
  rw [inG_iff hv, validWord]
  simp [hl, ← Nat.pow_mod]

variable (C)
/-- The parsed, bounded decryption rule evaluated by modular arithmetic. -/
noncomputable def arithDec (r : CramerShoup.Rest) (x : List Bool) : PMF (List Bool) :=
  match par C x with
  | none => PMF.pure [false]
  | some (v,w,z,c) =>
    let ρ := CramerShoup.rhoOf C r.s v w
    if validWord (C := C) v && validWord (C := C) w &&
        decide (z = prodP (C := C) v w ((r.σ₁+ρ*r.σ₂)%C.P.q) ((r.τ₁+ρ*r.τ₂)%C.P.q)) then
      (KDF.eval C.pK C.h v (prodP (C := C) v w r.σ r.τ)).bind fun k =>
        (AE.dec C.pC C.e k c).map (AE.decAnswerIn C.pC)
    else PMF.pure [false]

theorem csDec_eq_arithDec (hv : C.P.Valid) (r : CramerShoup.Rest) (x : List Bool) :
    CramerShoup.csDec C r x = arithDec C r x := by
  classical
  simp only [CramerShoup.csDec, arithDec, par]
  rcases hd : decodeArgs 4 x with _ | xs
  · rfl
  obtain ⟨hn, _⟩ := EtM.decodeArgs_some hd
  rcases xs with _ | ⟨v, _ | ⟨w, _ | ⟨z, _ | ⟨c, _ | ⟨e, es⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hn <;> try omega
  by_cases hg : CramerShoup.InG C v ∧ CramerShoup.InG C w
  · obtain ⟨hvg, hwg⟩ := hg
    have hvlen := ((inG_iff hv v).mp hvg).1
    have hwlen := ((inG_iff hv w).mp hwg).1
    simp only [hvg, hwg, and_self, ite_true, hvlen, hwlen, true_and]
    simp only [CramerShoup.decCore]
    by_cases he : z = C.P.elt (CramerShoup.fpE C r (CramerShoup.dlogOf C v)
        (CramerShoup.dlogOf C w) (CramerShoup.rhoOf C r.s v w))
    · have hz : z.length = C.P.width := he ▸ length_elt _
      by_cases hc : c.length ≤ C.ctLen
      · simp [he, length_elt, hc, (validWord_iff hv hvlen).mpr hvg, (validWord_iff hv hwlen).mpr hwg,
          prodP_reduced_eq hv hvg hwg, prodP_eq hv hvg hwg, CramerShoup.fpE, CramerShoup.fE,
          CramerShoup.symDec]
      · simp [hc, he, CramerShoup.symDec, PMF.bind_const]
    · rw [if_neg he]
      split_ifs <;> simp_all [validWord_iff hv hvlen, validWord_iff hv hwlen,
        prodP_reduced_eq hv hvg hwg, prodP_eq hv hvg hwg, CramerShoup.fpE]
  · simp only [hg, ite_false]
    split_ifs with hl
    · obtain ⟨hlv, hlw, _, _⟩ := hl
      simp [validWord_iff hv hlv, validWord_iff hv hlw, hg]
    · rfl

/-- Maximum length of the four inner ciphertext frames, including their delimiters. -/
def ciphertextBound : ℕ := 6*C.P.width + 2*C.ctLen + 4

theorem par_length {x v w z c : List Bool} (h : par C x = some (v,w,z,c)) :
    x.length ≤ ciphertextBound C := by
  unfold par at h
  rcases hd : decodeArgs 4 x with _ | xs <;> rw [hd] at h
  · contradiction
  obtain ⟨hn, hx⟩ := EtM.decodeArgs_some hd
  rcases xs with _ | ⟨v', _ | ⟨w', _ | ⟨z', _ | ⟨c', _ | ⟨e, es⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hn <;> try omega
  simp only at h
  split_ifs at h with hl
  · obtain ⟨hv,hw,hz,hc⟩ := hl
    rw [← hx]
    simp [ciphertextBound, Prog.encodeTuple_cons, Prog.encodeTuple_nil, hv, hw, hz]
    omega

theorem csDec_reject_long (hv : C.P.Valid) (r : CramerShoup.Rest) {x : List Bool}
    (hx : ciphertextBound C < x.length) : CramerShoup.csDec C r x = PMF.pure [false] := by
  rw [csDec_eq_arithDec C hv, arithDec]
  cases h : par C x with
  | none => rfl
  | some p =>
    obtain ⟨v,w,z,c⟩ := p
    have := par_length C h
    omega

/-- A reader retaining one extra bit beyond the longest admissible tuple has the exact
decryption law even on unbounded input words. -/
theorem csDec_take (hv : C.P.Valid) (r : CramerShoup.Rest) (x : List Bool) :
    CramerShoup.csDec C r (x.take (ciphertextBound C+1)) = CramerShoup.csDec C r x := by
  by_cases hx : x.length ≤ ciphertextBound C
  · rw [List.take_of_length_le (by omega)]
  · rw [csDec_reject_long C hv r (x := x) (by omega),
      csDec_reject_long C hv r (x := x.take _) (by simp; omega)]

end Foundations.CSM
