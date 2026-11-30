import Definitions.Def_Foundations_CramerShoup_RedTarget
import Definitions.Def_Foundations_CramerShoup_Pipeline
import Definitions.Def_Foundations_CramerShoup_Scan
import Definitions.Def_Foundations_Impl_EtM

/-! # Bounded extraction from arbitrary decryption queries

A well-formed subgroup pair occupies exactly four group widths plus two frame
delimiters. The extractor copies only these cells, even when the colliding query
has a very long tag or symmetric ciphertext.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

def pairLen := 4*C.P.width+2

def candidateMove : Move (Nb C) := Move.takeWord 1 0 (by decide) (pairLen C) (by
  have := width_le_Sz C; unfold pairLen Nb; omega)

noncomputable def candidateM := (candidateMove C).machine C

theorem run_candidateM (x : List Bool) :
    (candidateM C).run x = PMF.pure (x.take (pairLen C)) := by
  rw [candidateM,Move.machine,Route.run_machine]
  simp only [candidateMove,Move.takeWord,NumberKit.run_moveN (by decide : (1 : Fin 42) ≠ 0)]
  have h : pairLen C ≤ nn C + 1 := by have := width_le_Sz C; unfold pairLen nn Nb; omega
  simp [inputStore,List.take_take,Nat.min_eq_left h,Nat.min_eq_right h]

theorem bounded_candidateM : Bounded (fun C _ => candidateM C) :=
  bounded_route candidateMove (fun _ => by change 2 ≤ 1000; decide)

theorem candidate_prefix (v w tag c : List Bool)
    (hv : v.length = C.P.width) (hw : w.length = C.P.width) :
    (encodeTuple [v,w,tag,c]).take (pairLen C) = encodeTuple [v,w] := by
  have hl : (encodeTuple [v,w]).length = pairLen C := by
    simp [encodeTuple_cons,encodeTuple_nil,pairLen,hv,hw]; omega
  have he : encodeTuple [v,w,tag,c] = encodeTuple [v,w] ++ encodeTuple [tag,c] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [he,← hl,List.take_left]

theorem candidate_collides (r : CramerShoup.Rest) (β γ : ℕ) (x : List Bool)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (h : CramerShoup.Coll C r β γ x) :
    let m := x.take (pairLen C)
    let target := encodeTuple [C.P.elt β,C.P.elt γ]
    TCRHash.IsMsg C.pH m ∧ m ≠ target ∧ CramerShoup.dig C r.s m = CramerShoup.dig C r.s target := by
  obtain ⟨v,w,tag,c,hd,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,hne,he⟩ := h
  obtain ⟨_,rfl⟩ := EtM.decodeArgs_some hd
  dsimp only
  rw [candidate_prefix C _ _ _ _ (length_elt _) (length_elt _)]
  refine ⟨hdom _ _ ha hb,?_,he⟩
  intro h
  have eqs := encodeTuple_injective h
  simp only [List.cons.injEq,and_true] at eqs
  exact hne (Prod.ext eqs.1 eqs.2)

/-- Short malformed buffers also produce a candidate in the fixed-length hash domain. -/
def padPair (x : List Bool) := (x.take (pairLen C) ++ List.replicate (pairLen C) false).take (pairLen C)

def paddedCandidateMove : Move (Nb C) :=
  let h : pairLen C ≤ Nb C := by have := width_le_Sz C; unfold pairLen Nb; omega
  (Move.takeWord 3 0 (by decide) (pairLen C) h).seq <|
  (Move.literal 4 (List.replicate (pairLen C) false)).seq <|
  (Move.takeWord 3 4 (by decide) (pairLen C) h).seq <|
  Move.takeWord 1 3 (by decide) (pairLen C) h

noncomputable def paddedCandidateM := (paddedCandidateMove C).machine C

theorem bounded_paddedCandidateM : Bounded (fun C _ => paddedCandidateM C) :=
  bounded_route paddedCandidateMove (fun _ => by simp only [paddedCandidateMove,Move.seq,Move.takeWord,Move.literal,Route.seq,Route.literal]; decide)

theorem run_paddedCandidateM (x : List Bool) :
    (paddedCandidateM C).run x = PMF.pure (padPair C x) := by
  let y := x.take (nn C+1)
  have h : pairLen C ≤ Nb C := by have := width_le_Sz C; unfold Nb pairLen; omega
  have h' : pairLen C ≤ nn C+1 := by unfold nn; omega
  have ok : (paddedCandidateMove C).ready (inputStore 0 y) := by
    simp [paddedCandidateMove,Move.seq,Move.takeWord,Move.literal,inputStore,h]
  rw [paddedCandidateM,Move.machine,Route.run_machine]
  change PMF.pure (run _ (inputStore 0 y) 1) = _
  rw [(paddedCandidateMove C).law _ ok]
  simp [paddedCandidateMove,Move.seq,Move.takeWord,Move.literal,inputStore,y,padPair,
    List.take_take,Nat.min_eq_left h',Nat.min_eq_right h']

theorem padPair_length (x : List Bool) : (padPair C x).length = pairLen C := by
  simp [padPair]

theorem padPair_preserves_collision (r : CramerShoup.Rest) (β γ : ℕ) (x : List Bool)
    (h : CramerShoup.Coll C r β γ x) : padPair C x = x.take (pairLen C) := by
  obtain ⟨v,w,tag,c,hd,⟨a,_,rfl⟩,⟨b,_,rfl⟩,_,_⟩ := h
  obtain ⟨_,rfl⟩ := EtM.decodeArgs_some hd
  unfold padPair
  rw [candidate_prefix C _ _ _ _ (length_elt _) (length_elt _)]
  have len : (encodeTuple [C.P.elt a,C.P.elt b]).length = pairLen C := by
    simp [encodeTuple_cons,encodeTuple_nil,pairLen,length_elt]; omega
  conv_lhs => lhs; rw [← len]
  exact List.take_left

end Foundations.CSM
