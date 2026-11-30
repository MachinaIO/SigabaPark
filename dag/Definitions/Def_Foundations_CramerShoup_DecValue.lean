import Definitions.Def_Foundations_CramerShoup_Fields
import Definitions.Def_Foundations_CramerShoup_DecArithmetic
import Definitions.Def_Foundations_CramerShoup_Calculate

/-! # Specification of the bounded decryption computation

The machine reconstructs the four-field ciphertext and tests its two
subgroup equations. Exact reconstruction detects malformed encodings.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM
variable (C : CramerShoup.Comp)

def qPower (v : List Bool) := powerWord C (C.P.elt 0) v (ex C C.P.q)
def pairPower (v w : List Bool) (a b : ℕ) :=
  powerWord C (powerWord C (C.P.elt 0) v (ex C a)) w (ex C b)

noncomputable def tagWord (r : CramerShoup.Rest) (v w : List Bool) :=
  powerWord C (pairPower C v w r.σ₁ r.τ₁) (pairPower C v w r.σ₂ r.τ₂)
    (CramerShoup.dig C r.s (encodeTuple [v,w]))

def DV (ct : List Bool) := canon C (rawV C ct)
def DW (ct : List Bool) := canon C (rawW C ct)

noncomputable def gate (r : CramerShoup.Rest) (ct : List Bool) : Prop :=
  let v := DV C ct
  let w := DW C ct
  qPower C v = C.P.elt 0 ∧ qPower C w = C.P.elt 0 ∧
    ct = encodeTuple [v,w,tagWord C r v w,rawC C ct]

theorem qPower_iff (hv : C.P.Valid) (v : List Bool) (hr : residue C v) :
    qPower C v = C.P.elt 0 ↔ CramerShoup.InG C v := by
  have he : val (ex C C.P.q) = C.P.q := ModArith.toBits_lt_val (SchnorrImpl.q_lt_W hv)
  have ho : 1 % C.P.p = 1 := Nat.mod_eq_of_lt hv.1.one_lt
  have hg := residue_power C hv (C.P.elt 0) v (ex C C.P.q)
  have hn : val (qPower C v) = val v ^ C.P.q % C.P.p := by
    unfold qPower powerWord
    rw [val_elt hv,pow_zero,ho,one_mul,he,ModArith.toBits_lt_val]
    exact (Nat.mod_lt _ (p_pos hv)).trans (DHM.DHImpl.valid_facts hv).2.2.2
  rw [inG_iff hv]
  constructor
  · intro e
    exact ⟨hr.1,hr.2, by rw [← hn,e,val_elt hv,pow_zero,ho]⟩
  · intro h
    rw [qPower,powerWord,val_elt hv,pow_zero,ho,one_mul,he,h.2.2,elt_eq_toBits,pow_zero,ho]

theorem pairPower_elt (hv : C.P.Valid) (i j a b : ℕ) (ha : a < C.P.q) (hb : b < C.P.q) :
    pairPower C (C.P.elt i) (C.P.elt j) a b = C.P.elt (i*a+j*b) := by
  simp only [pairPower,powerWord_elt C hv,val_ex C hv ha,val_ex C hv hb,Nat.zero_add]

theorem sharedWord_spec (hv : C.P.Valid) (r : CramerShoup.Rest) (v w : List Bool)
    (hg : CramerShoup.InG C v) (hh : CramerShoup.InG C w)
    (ha : r.σ < C.P.q) (hb : r.τ < C.P.q) :
    pairPower C v w r.σ r.τ = C.P.elt (CramerShoup.fE C r (CramerShoup.dlogOf C v) (CramerShoup.dlogOf C w)) := by
  unfold CramerShoup.fE
  rw [elt_mod_q hv]
  simpa only [(elt_dlogOf hv hg).1,(elt_dlogOf hv hh).1] using
    pairPower_elt C hv (CramerShoup.dlogOf C v) (CramerShoup.dlogOf C w) _ _ ha hb

theorem tagWord_spec (hv : C.P.Valid) (r : CramerShoup.Rest) (v w : List Bool)
    (hg : CramerShoup.InG C v) (hh : CramerShoup.InG C w)
    (ha : r.σ₁ < C.P.q) (hb : r.τ₁ < C.P.q) (ha' : r.σ₂ < C.P.q) (hb' : r.τ₂ < C.P.q) :
    tagWord C r v w = C.P.elt (CramerShoup.fpE C r (CramerShoup.dlogOf C v)
      (CramerShoup.dlogOf C w) (CramerShoup.rhoOf C r.s v w)) := by
  let i := CramerShoup.dlogOf C v
  let j := CramerShoup.dlogOf C w
  let d := val (CramerShoup.dig C r.s (encodeTuple [v,w]))
  have pp (a b : ℕ) (a' : a < C.P.q) (b' : b < C.P.q) :
      pairPower C v w a b = C.P.elt (i*a+j*b) := by
    simpa only [i,j,(elt_dlogOf hv hg).1,(elt_dlogOf hv hh).1] using pairPower_elt C hv i j a b a' b'
  rw [tagWord,pp _ _ ha hb,pp _ _ ha' hb',powerWord_elt C hv,CramerShoup.fpE,CramerShoup.rhoOf,digestVal_eq]
  change C.P.elt (i*r.σ₁+j*r.τ₁+(i*r.σ₂+j*r.τ₂)*d) =
    C.P.elt ((i*(r.σ₁+d % C.P.q*r.σ₂)+j*(r.τ₁+d % C.P.q*r.τ₂))%C.P.q)
  rw [← elt_mod_q hv (i*r.σ₁+j*r.τ₁+(i*r.σ₂+j*r.τ₂)*d)]
  congr 1
  rw [show i*r.σ₁+j*r.τ₁+(i*r.σ₂+j*r.τ₂)*d = i*(r.σ₁+d*r.σ₂)+j*(r.τ₁+d*r.τ₂) by ring]
  exact ((Nat.ModEq.refl i).mul ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).symm.mul_right _))).add
    ((Nat.ModEq.refl j).mul ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).symm.mul_right _)))

theorem fields_exact (hv : C.P.Valid) (v w z c : List Bool) (hg : CramerShoup.InG C v)
    (hh : CramerShoup.InG C w) (hz : z.length = C.P.width) (hc : c.length ≤ C.ctLen) :
    let x := encodeTuple [v,w,z,c]
    DV C x = v ∧ DW C x = w ∧ rawC C x = c := by
  have hv' := ((inG_iff hv _).mp hg).1
  have hw' := ((inG_iff hv _).mp hh).1
  have h := width_le_Sz C
  have ht : C.ctLen ≤ Sz C := by unfold Sz; omega
  have h1 : v.length < Nb C := by unfold Nb; omega
  have h2 : w.length < Nb C := by unfold Nb; omega
  have h3 : z.length < Nb C := by unfold Nb; omega
  have h4 : c.length < Nb C := by unfold Nb; omega
  simp only [DV,DW,rawV,rawW,rawC,Prog.encodeTuple_cons,scan_frame _ _ _ h1,
    scan_frame _ _ _ h2,scan_frame _ _ _ h3,scan_frame _ _ _ h4,
    List.take_of_length_le hc,canon_eq_of_inG C hv hg,canon_eq_of_inG C hv hh,and_self]

open Classical in
noncomputable def checkedDec (r : CramerShoup.Rest) (ct : List Bool) : PMF (List Bool) :=
  if gate C r ct then
    (KDF.eval C.pK C.h (DV C ct) (pairPower C (DV C ct) (DW C ct) r.σ r.τ)).bind fun k =>
      (AE.dec C.pC C.e k (rawC C ct)).map (AE.decAnswerIn C.pC)
  else PMF.pure [false]

theorem checkedDec_eq (hv : C.P.Valid) (r : CramerShoup.Rest) (ct : List Bool)
    (ha : r.σ < C.P.q) (hb : r.τ < C.P.q) (ha1 : r.σ₁ < C.P.q) (hb1 : r.τ₁ < C.P.q)
    (ha2 : r.σ₂ < C.P.q) (hb2 : r.τ₂ < C.P.q) :
    checkedDec C r ct = CramerShoup.csDec C r ct := by
  classical
  by_cases ok : gate C r ct
  · obtain ⟨ev,ew,et⟩ := ok
    have vg := (qPower_iff C hv _ (residue_canon C hv _)).mp ev
    have wg := (qPower_iff C hv _ (residue_canon C hv _)).mp ew
    have hd : decodeArgs 4 ct = some [DV C ct,DW C ct,tagWord C r (DV C ct) (DW C ct),rawC C ct] := by
      conv_lhs => rw [et]
      exact CPACipher.decodeArgs_encodeTuple [_,_,_,_]
    rw [checkedDec,if_pos ⟨ev,ew,et⟩,CramerShoup.csDec,hd]
    simp only
    rw [if_pos ⟨vg,wg⟩,CramerShoup.decCore,
      if_pos (tagWord_spec C hv r (DV C ct) (DW C ct) vg wg ha1 hb1 ha2 hb2), sharedWord_spec C hv r (DV C ct) (DW C ct) vg wg ha hb]
    simp only [CramerShoup.symDec,if_pos (raw_lengths C ct).2.2]
  · rw [checkedDec,if_neg ok,CramerShoup.csDec]
    rcases hd : decodeArgs 4 ct with _ | xs
    · rfl
    obtain ⟨hn,he⟩ := EtM.decodeArgs_some hd
    rcases xs with _ | ⟨v,_ | ⟨w,_ | ⟨z,_ | ⟨c,_ | ⟨u,us⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons,List.length_nil] at hn <;> try omega
    simp only
    by_cases hg : CramerShoup.InG C v ∧ CramerShoup.InG C w
    · rw [if_pos hg,CramerShoup.decCore]
      split_ifs with hz
      · by_cases hc : c.length ≤ C.ctLen
        · exfalso
          apply ok
          obtain ⟨h1,h2,h3⟩ := fields_exact C hv v w z c hg.1 hg.2 (hz ▸ length_elt _) hc
          rw [he] at h1 h2 h3
          simp only [gate,h1,h2,h3]
          exact ⟨(qPower_iff C hv _ (h1 ▸ residue_canon C hv _)).mpr hg.1,
            (qPower_iff C hv _ (h2 ▸ residue_canon C hv _)).mpr hg.2,
            by rw [tagWord_spec C hv r v w hg.1 hg.2 ha1 hb1 ha2 hb2,← hz]; exact he.symm⟩
        · simp [CramerShoup.symDec,hc,PMF.bind_const]
      · rfl
    · rw [if_neg hg]

end Foundations.CSM
