import Definitions.Def_Foundations_CramerShoup_RedLine
import Definitions.Def_Foundations_CramerShoup_RedCollision
import Definitions.Def_Foundations_CramerShoup_Decrypt

/-! # Filtering a real decryption in the KDF and cipher wrappers

Once the underlying decryption already rejects, either result of the line or
collision test gives the same reply. On a well-formed ciphertext passing the
real gate, the two tests implement exactly the extra rejections in Game 5.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

theorem dqL_reject_long (hv : C.P.Valid) (α β γ : ℕ) (r : CramerShoup.Rest)
    (x : List Bool) (hx : ciphertextBound C < x.length) :
    CramerShoup.dqL C α r β γ x = PMF.pure [false] := by
  simp [CramerShoup.dqL,csDec_reject_long C hv r hx]

theorem dqL_take (hv : C.P.Valid) (α β γ : ℕ) (r : CramerShoup.Rest) (x : List Bool) :
    CramerShoup.dqL C α r β γ (x.take (ciphertextBound C + 1)) = CramerShoup.dqL C α r β γ x := by
  by_cases h : x.length ≤ ciphertextBound C
  · rw [List.take_of_length_le (by omega)]
  · rw [dqL_reject_long C hv _ _ _ _ _ (by simp; omega),dqL_reject_long C hv _ _ _ _ _ (by omega)]

theorem gate_fields (hv : C.P.Valid) (r : CramerShoup.Rest) (x : List Bool) (h : gate C r x) :
    CramerShoup.InG C (DV C x) ∧ CramerShoup.InG C (DW C x) ∧
      decodeArgs 4 x = some [DV C x,DW C x,tagWord C r (DV C x) (DW C x),rawC C x] := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨(qPower_iff C hv _ (residue_canon C hv _)).mp h1,
    (qPower_iff C hv _ (residue_canon C hv _)).mp h2,
    (congrArg (decodeArgs 4) h3).trans (CPACipher.decodeArgs_encodeTuple [_,_,_,_])⟩

theorem offL_gate (hv : C.P.Valid) (α : ℕ) (ha : α < C.P.q) (r : CramerShoup.Rest) (x : List Bool)
    (h : gate C r x) : CramerShoup.OffL C α x ↔
      powerWord C (C.P.elt 0) (DV C x) (ex C α) ≠ DW C x := by
  obtain ⟨hg,hh,hd⟩ := gate_fields C hv r x h
  rw [ne_eq, line_power_iff C hv α ha _ _ hg hh]
  constructor
  · rintro ⟨v,w,z,c,he,_,_,hne⟩
    rw [hd] at he; simp only [Option.some.injEq,List.cons.injEq,and_true] at he
    simpa only [he.1,he.2.1] using hne
  · exact fun hn => ⟨_,_,_,_,hd,hg,hh,hn⟩

theorem coll_gate (hv : C.P.Valid) (β γ : ℕ) (r : CramerShoup.Rest) (x : List Bool)
    (h : gate C r x) :
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    let m := padPair C x
    CramerShoup.Coll C r β γ x ↔ target ≠ m ∧ CramerShoup.dig C r.s m = CramerShoup.dig C r.s target := by
  dsimp only
  obtain ⟨hg,hh,hd⟩ := gate_fields C hv r x h
  have hm : padPair C x = encodeTuple [DV C x,DW C x] := by
    have hp := congrArg (fun y => y.take (pairLen C)) h.2.2
    change x.take (pairLen C) = (encodeTuple [DV C x,DW C x,_,_]).take (pairLen C) at hp
    rw [candidate_prefix C (DV C x) (DW C x) _ _ (canon_length C _) (canon_length C _)] at hp
    unfold padPair
    rw [hp]
    have hl : (encodeTuple [DV C x,DW C x]).length = pairLen C := by
      simp [DV,DW,encodeTuple_cons,encodeTuple_nil,canon_length,pairLen]; omega
    conv_lhs => lhs; rw [← hl]
    exact List.take_left
  rw [hm]
  have eqp : (DV C x,DW C x) = (C.P.elt β,C.P.elt γ) ↔
      encodeTuple [C.P.elt β,C.P.elt γ] = encodeTuple [DV C x,DW C x] := by
    rw [encodeTuple_injective.eq_iff]
    simp [Prod.mk.injEq,eq_comm]
  constructor
  · rintro ⟨v,w,z,c,he,_,_,hne,hdig⟩
    rw [hd] at he; simp only [Option.some.injEq,List.cons.injEq,and_true] at he
    rw [← he.1,← he.2.1] at hne hdig
    exact ⟨fun e => hne (eqp.mpr e),hdig⟩
  · rintro ⟨hne,hdig⟩
    exact ⟨_,_,_,_,hd,hg,hh,fun e => hne (eqp.mp e),hdig⟩

theorem dqL_of_screen (hv : C.P.Valid) (α β γ t : ℕ) (ha : α < C.P.q) (r : CramerShoup.Rest)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) (x : List Bool)
    (reject : Bool) (h : gate C r x →
      (reject = true ↔ CramerShoup.OffL C α x ∨ CramerShoup.Coll C r β γ x)) :
    (if reject then PMF.pure [false] else CramerShoup.csDec C r x) = CramerShoup.dqL C α r β γ x := by
  by_cases hg : gate C r x
  · unfold CramerShoup.dqL
    by_cases he : reject = true
    · rw [if_pos he,if_pos ((h hg).mp he)]
    · rw [if_neg he,if_neg (fun k => he ((h hg).mpr k))]
  · obtain ⟨_,a,b,c,d,e,f⟩ := rest_bounds C hv t hr
    have hf := checkedDec_eq C hv r x a b c d e f
    rw [checkedDec,if_neg hg] at hf
    simp [CramerShoup.dqL,← hf]

end Foundations.CSM
