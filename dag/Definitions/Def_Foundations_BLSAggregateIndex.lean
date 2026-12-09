import Definitions.Def_Foundations_BLSAggregateClient
import Definitions.Def_Foundations_BLSRecognizedLookup

namespace Foundations.BLSAggregateIndex
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSAggregateROM BLSAggregateClient BLSGroupROM
variable {I : Type} (P : Certified.Params) (code : I ↪ Word)

def bytes : Idx P I → Word
  | .inl (none,i) => encodeTuple [[false],[],code i]
  | .inl (some k,i) => encodeTuple [[true],k.val,code i]
  | .inr k => encodeTuple [[],k.val,[]]

def index : Idx P I ↪ Word where
  toFun := bytes P code
  inj' := by
    rintro (⟨_|k,i⟩|k) (⟨_|j,m⟩|j) h <;> have e := encodeTuple_injective h
    all_goals simp only [List.cons.injEq,List.cons_ne_nil,Bool.false_ne_true,
      true_and,and_true,false_and,and_false,EmbeddingLike.apply_eq_iff_eq,
      Subtype.coe_inj] at e
    all_goals grind

def width (L : ℕ) := 2*(1+(4*P.val.curve.width+1)+L)+3

theorem key_len (k : Key P) : k.val.length=4*P.val.curve.width+1 := by
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp k.property
  rw [←eq,BLSReference.g2_len]

theorem length (L : ℕ) (h : ∀ i,(code i).length≤L) (j : Idx P I) :
    ((index P code) j).length≤width P L := by
  change (bytes P code j).length ≤ _
  rcases j with ⟨_|k,i⟩|k
  all_goals simp only [index,Function.Embedding.coeFn_mk,bytes,PRFMAC.length_three,List.length_cons,List.length_nil,key_len,width]
  all_goals first | have := h i;omega | omega

local instance [DecidableEq I] : BEq (Idx P I) := instBEqOfDecidableEq

/-- Lookup uses the same serialized table for marks, key-dependent masks, and possession masks. -/
theorem access [DecidableEq I] (Q t L N : ℕ) (h : ∀ i,(code i).length≤L) (j : Idx P I)
    (st : List (Idx P I × Entry P)) (hn : st.length≤N) :
    (BLSRecognizedLookup.lookup P Q t (width P L) N).M.run
      (BLSRecognizedLookup.packet (index P code j) (BLSCacheMachine.repr (index P code) (BLSPrivateLookup.wire P) st)) =
    (memoize (fun _ : Idx P I => BLSBoundedReduction.entries P Q t) j st).map
      (fun (v,s) => BLSCacheMachine.output (BLSCacheMachine.repr (index P code) (BLSPrivateLookup.wire P) s)
        (BLSPrivateLookup.wire P v)) :=
  BLSRecognizedLookup.memoized P (index P code) Q t _ N j st (length P code L h j) hn
    (fun a _ => length P code L h a.1)

end Foundations.BLSAggregateIndex
