import Definitions.Def_Foundations_CramerShoup_Router
import Definitions.Def_Foundations_CramerShoup_DecArithmetic

/-! # Bounding the outer decryption input

All secret keys have the same encoded length. The machine replaces an overly
long outer input with a dummy key and an empty ciphertext. Both ciphertexts
have the rejection law.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM ElGamalM

variable (C : CramerShoup.Comp)

def skLength := 2*C.pH.keyLen+1+6*(2*W C+1)
def outerBound := 2*(pwE C).length + 2*skLength C + 2*ciphertextBound C + 3
def dummyRest : CramerShoup.Rest := ⟨List.replicate C.pH.keyLen false,0,0,0,0,0,0⟩
def decInput (r : CramerShoup.Rest) (x : List Bool) := encodeTuple [pwE C,st C r,x]
def dummyInput := decInput C (dummyRest C) []

theorem length_decInput (r : CramerShoup.Rest) {x : List Bool} (h : r.s.length = C.pH.keyLen) :
    (decInput C r x).length = 2*(pwE C).length + 2*skLength C + 2*x.length + 3 := by
  simp [decInput,st,ex,skLength,Prog.encodeTuple_cons,Prog.encodeTuple_nil,h,length_toBits]
  omega

theorem outerBound_le : outerBound C ≤ Nb C := by
  simp only [outerBound,skLength,ciphertextBound,Nb,Sz,W,DHImpl.W]; omega

theorem dummy_length : (dummyInput C).length ≤ Nb C := by
  have hd : (dummyRest C).s.length = C.pH.keyLen := by simp [dummyRest]
  have := outerBound_le C
  rw [dummyInput, length_decInput C _ hd]
  unfold outerBound at *
  simp; omega

def clipRoute : Route (Nb C) where
  prog := .prim (.copy 2 0) ⨾ NumberKit.dropN 2 (outerBound C) ⨾
    .ifBlank 2 (.prim (.copy 1 0)) (NumberKit.emitW 1 (dummyInput C))
  loops := ⟨trivial, DHM.lf_dropN _ _, trivial,lf_emitW _ _⟩
  coins := SchnorrImpl.cf_seq (by rfl) (SchnorrImpl.cf_seq (NumberKit.coinFree_dropN _ _)
    (EtMM.cf_ifBlank (by rfl) (NumberKit.coinFree_emitW _ _)))
  weight := 7
  count := by simp only [pcount,DHM.pcount_dropN,pcount_emitW]; have := outerBound_le C; have := dummy_length C; omega

noncomputable def clipM := (clipRoute C).machine C

theorem run_clipM (r : CramerShoup.Rest) (x : List Bool) (hs : r.s.length = C.pH.keyLen) :
    (clipM C).run (decInput C r x) =
      PMF.pure (if x.length ≤ ciphertextBound C then decInput C r x else dummyInput C) := by
  rw [clipM,Route.run_machine]
  let w := decInput C r x
  have hw : w.length = 2*(pwE C).length + 2*skLength C + 2*x.length + 3 := length_decInput C r hs
  have hlim : outerBound C ≤ nn C := by have := outerBound_le C; unfold nn; omega
  change PMF.pure (run _ (inputStore 0 (w.take (nn C+1))) 1) = _
  simp only [clipRoute,run_seq, run_prim,Prim.apply,NumberKit.run_dropN,run_ifBlank, Function.update_self]
  by_cases h : x.length ≤ ciphertextBound C
  · have he : w.length ≤ outerBound C := by unfold outerBound; omega
    have hb : (w.take (nn C+1)).drop (outerBound C) = [] := by
      rw [List.take_of_length_le (by omega)]; exact List.drop_eq_nil_of_le he
    simp [inputStore,h, hb, List.take_of_length_le (show w.length ≤ nn C+1 by omega),
      List.drop_eq_nil_of_le he, run_prim,Prim.apply,w]
  · have he : outerBound C < w.length := by unfold outerBound; omega
    have hb : (w.take (nn C+1)).drop (outerBound C) ≠ [] := by
      intro heq
      have hh := congrArg List.length heq
      simp at hh; omega
    simp [inputStore,h,hb, NumberKit.run_emitW]

theorem dec_empty (r : CramerShoup.Rest) : CramerShoup.csDec C r [] = PMF.pure [false] := by
  have hd : decodeArgs 4 [] = none := by
    cases h : decodeArgs 4 [] with
    | none => rfl
    | some xs =>
      obtain ⟨hl,he⟩ := EtM.decodeArgs_some h
      cases xs with
      | nil => simp at hl
      | cons w ws =>
        have hn := congrArg List.length he
        simp [Prog.encodeTuple_cons] at hn
  simp [CramerShoup.csDec,hd]

end Foundations.CSM
