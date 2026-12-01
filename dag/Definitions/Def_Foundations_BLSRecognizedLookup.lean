import Definitions.Def_Foundations_BLSAdmission
import Definitions.Def_Foundations_BLSPrivateLookup

/-! # Costed recognition, bounded sampling and memoization in a single machine -/
namespace Foundations.BLSRecognizedLookup
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ROM BLSGroupROM BLSRecognition
open BLSPrivateLookup BLSCacheMachine Cascade.RedLookup GGM GGMHM MerkleBounds ShamirRoot

def entryBound (P : Certified.Params) (L : ℕ) := 2*(L+BLSEntryMachine.widthOf P.val.q)+6
def packetBound (P : Certified.Params) (L N : ℕ) :=
  8*(N*(2*entryBound P L+1)+L+BLSEntryMachine.widthOf P.val.q+4)

def packet (q : Word) (st : VTable) := encodeTuple [[],q,tableWord st]

theorem fitEntry (P : Certified.Params) (L : ℕ) (w : Word) (v : BLSGroupROM.Entry P) (h : w.length≤L) :
    EntOK (entryBound P L) (w,wire P v) := by
  simp [EntOK,encE,wire,entryBound,PRFMAC.length_three];omega

theorem fits (P : Certified.Params) (L N : ℕ) (q : Word) (st : VTable) (hq : q.length≤L)
    (hn : st.length≤N) (ok : ∀ a∈st,EntOK (entryBound P L) a) :
    (packet q st).length≤packetBound P L N ∧ ∀ v,
      (encodeTuple [BLSEntryMachine.encode P v,q,tableWord st]).length≤packetBound P L N ∧
      (encodeTuple [[(wire P v).1],(wire P v).2,q,tableWord st]).length≤packetBound P L N := by
  have h := (length_tableWord (entryBound P L) st ok).trans (Nat.mul_le_mul_right _ hn)
  simp [packet,packetBound,BLSEntryMachine.encode,wire,encodeTuple_cons,encodeTuple_nil,length_frame]
  constructor
  · omega
  · constructor <;> omega

noncomputable def lookup (P : Certified.Params) (Q t L N : ℕ) :=
  BLSPrivateLookup.stage P Q t (entryBound P L) N (packetBound P L N)

theorem memoized {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
    (Q t L N : ℕ) (i : I) (st : List (I × BLSGroupROM.Entry P))
    (hi : (code i).length≤L) (hn : st.length≤N) (hist : ∀ a∈st,(code a.1).length≤L) :
    (lookup P Q t L N).M.run (packet (code i) (repr code (wire P) st)) =
      (memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st).map
        (fun (v,s) => output (repr code (wire P) s) (wire P v)) := by
  let st' := repr code (wire P) st
  have good : ∀ a ∈ st',EntOK (entryBound P L) a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact fitEntry P L _ _ (hist x hx)
  have hf := fits P L N (code i) st' hi (by simpa [st',BLSCacheMachine.repr] using hn) good
  rw [lookup,packet,runs _ _ _ _ _ _ _ _ hf.1 (fun v => (hf.2 v).1) (fun v => (hf.2 v).2)]
  exact implements code (wire P) _ _ _ i st hn good (fun v => fitEntry P L _ v hi)

def guardedInput (q fallback : Word) (st : VTable) := encodeTuple [q,fallback,packet q st]

noncomputable def guarded {I : Type} (P : Certified.Params) {code : I ↪ Word} (R : Message code)
    (Q t L N B : ℕ) := BLSAdmission.stage R B (lookup P Q t L N)

theorem accept {I : Type} [DecidableEq I] (P : Certified.Params) {code : I ↪ Word} (R : Message code)
    (Q t L N B : ℕ) (i : I) (st : List (I × BLSGroupROM.Entry P)) (fallback : Word)
    (hi : (code i).length≤L) (hn : st.length≤N) (hist : ∀ a∈st,(code a.1).length≤L)
    (hb : (guardedInput (code i) fallback (repr code (wire P) st)).length≤B) :
    (guarded P R Q t L N B).M.run (guardedInput (code i) fallback (repr code (wire P) st)) =
      (memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st).map
        (fun (v,s) => output (repr code (wire P) s) (wire P v)) := by
  classical
  rw [guarded,guardedInput,BLSAdmission.law _ _ _ _ _ _ hb,if_pos ⟨i,rfl⟩]
  exact memoized P code Q t L N i st hi hn hist

theorem reject {I : Type} (P : Certified.Params) {code : I ↪ Word} (R : Message code)
    (Q t L N B : ℕ) (q fallback : Word) (st : VTable) (bad : ¬∃ i,code i=q)
    (hb : (guardedInput q fallback st).length≤B) :
    (guarded P R Q t L N B).M.run (guardedInput q fallback st) = PMF.pure fallback := by
  classical
  rw [guarded,guardedInput,BLSAdmission.law _ _ _ _ _ _ hb,if_neg bad]

end Foundations.BLSRecognizedLookup
