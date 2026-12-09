import Definitions.Def_Foundations_MerkleTree_WordPattern
import Definitions.Def_Foundations_MerkleTree_PostLoop

/-! # Exact shape of a purported Merkle collision
Each public position determines one framed pattern. The pattern constrains both
nested proofs and the unary position while accepting arbitrary digest and item bits.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTS MTQ Pattern

def proofPat (q : Params) := tuple (List.replicate q.depth (List.replicate q.digestLen none))
def outPat (q : Params) (j : ℕ) := tuple [List.replicate q.digestLen none,(unary (j+1)).map some,
  List.replicate q.itemLen none,proofPat q,List.replicate q.itemLen none,proofPat q]

def form (q : Params) (j : ℕ) (y x x' : List Bool) (ss ss' : List (List Bool)) :=
  y.length = q.digestLen ∧ x.length = q.itemLen ∧ x'.length = q.itemLen ∧
  ss.length = q.depth ∧ (∀ w ∈ ss, w.length = q.digestLen) ∧
  ss'.length = q.depth ∧ ∀ w ∈ ss', w.length = q.digestLen

def raw (j : ℕ) (y x x' : List Bool) (ss ss' : List (List Bool)) :=
  encodeTuple [y,unary (j+1),x,encodeTuple ss,x',encodeTuple ss']

theorem match_iff (q : Params) (j : ℕ) (w : List Bool) :
    fits (outPat q j) w = true ↔ ∃ y x x' ss ss', form q j y x x' ss ss' ∧ w = raw j y x x' ss ss' := by
  simp only [outPat,tuple,frame_iff,proofPat,wild_iff,literal_iff,sibs_iff,fits,List.isEmpty_iff]
  constructor
  · rintro ⟨y,_,hy,⟨_,_,rfl,⟨x,_,hx,⟨_,_,⟨ss,hs,hss,rfl⟩,⟨x',_,hx',⟨_,_,⟨tt,ht,htt,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨y,x,x',ss,tt,⟨hy,hx,hx',hs,hss,ht,htt⟩,rfl⟩
  · rintro ⟨y,x,x',ss,tt,⟨hy,hx,hx',hs,hss,ht,htt⟩,rfl⟩
    exact ⟨_,_,hy,⟨_,_,rfl,⟨_,_,hx,⟨_,_,⟨_,hs,hss,rfl⟩,⟨_,_,hx',⟨_,_,⟨_,ht,htt,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem pData_raw (q : Params) (j : ℕ) (hj : j < 2^q.depth) (y x x' : List Bool) (ss tt : List (List Bool))
    (h : form q j y x x' ss tt) : pData q (raw j y x x' ss tt) = some (j,x,x',ss,tt) := by
  obtain ⟨hy,hx,hx',hs,hss,ht,htt⟩ := h
  have h6 := decodeArgs_encodeTuple [y,unary (j+1),x,encodeTuple ss,x',encodeTuple tt]
  have h1 := decodeArgs_encodeTuple ss; have h2 := decodeArgs_encodeTuple tt
  rw [hs] at h1; rw [ht] at h2
  change decodeArgs 6 _ = _ at h6
  have hw : WellFormed q y (unary (j+1)) x x' ss tt := by
    exact ⟨hy,by simp [IsPosW,unary]; omega,hx,hx',hss,htt⟩
  simp only [pData,raw,h6,h1,h2,if_pos hw]; simp [unary]

theorem pData_has_match (q : Params) (w : List Bool) {p} (h : pData q w = some p) :
    ∃ j < 2^q.depth, fits (outPat q j) w = true := by
  unfold pData at h
  split at h
  · next y iw x a x' b h6 =>
    split at h
    · next ss tt hs ht =>
      split at h
      · next hw =>
        obtain ⟨hy,⟨hu,hpos,hbig⟩,hx,hx',hss,htt⟩ := hw
        obtain ⟨es,ew⟩ := length_of_decodeArgs hs; obtain ⟨et,ev⟩ := length_of_decodeArgs ht
        refine ⟨iw.length-1,by omega,(match_iff ..).2 ⟨y,x,x',ss,tt,
          ⟨hy,hx,hx',es,hss,et,htt⟩,?_⟩⟩
        rw [← (length_of_decodeArgs h6).2,raw,show iw.length-1+1 = iw.length by omega,← hu,ew,ev]
      · contradiction
    · contradiction
  · contradiction

theorem len_proofPat (q : Params) : (proofPat q).length = q.depth*(2*q.digestLen+1) := by
  have H (d : ℕ) : (tuple (List.replicate d (List.replicate q.digestLen none))).length = d*(2*q.digestLen+1) := by
    induction d with
    | zero => simp [tuple]
    | succ d ih => rw [List.replicate_succ,tuple,List.length_append,len_frame,List.length_replicate,ih]; ring
  exact H _

theorem len_outPat (q : Params) (j : ℕ) (hj : j < 2^q.depth) : (outPat q j).length ≤ outBound q := by
  simp [outPat,tuple,len_frame,unary,len_proofPat,outBound]; omega

end Foundations.MerkleTree.MTP
