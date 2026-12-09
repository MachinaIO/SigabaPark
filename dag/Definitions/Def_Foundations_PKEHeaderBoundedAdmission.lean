import Definitions.Def_Foundations_PKEHeaderAdmission

/-! Bounded canonical-query recognition. Enumerating only lengths up to the
adversary clock gives a polynomial program even for sparsely encoded,
arbitrarily large declared message lengths. -/
namespace Foundations.PKE.HeaderAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MerkleTree.MTP.Pattern

def candidates (p : Params) (Q : ℕ) := (List.range (Q+1)).filter (fun n => n∈p.msgLens)
def boundedEnc (p : Params) (Q D : ℕ) := (candidates p Q).map fun n => shape [n,n,D]

theorem bounded_law (p : Params) (Q D : ℕ) (x : W) (hx : x.length≤Q) :
    ((boundedEnc p Q D).any fun pat => fits pat x) = (HeaderRelay.admit p D x).isSome := by
  rw [←enc_law]
  apply Bool.eq_iff_iff.mpr
  simp only [boundedEnc,candidates,encPatterns,List.any_map,List.any_eq_true,List.mem_filter,
    List.mem_range,decide_eq_true_eq,Finset.mem_sort,Function.comp_def]
  constructor
  · rintro ⟨n,⟨_,hn⟩,h⟩;exact ⟨n,hn,h⟩
  · rintro ⟨n,hn,h⟩
    refine ⟨n,⟨?_,hn⟩,h⟩
    obtain ⟨ws,he,rfl⟩ := (shape_iff ..).1 h
    obtain _|⟨m,_|⟨v,_|⟨d,_|⟨_,_⟩⟩⟩⟩ := ws <;> simp at he
    simp [ElGamalR.length_encodeTuple] at hx
    omega

private theorem frame_len (pat : Pat) : (MerkleTree.MTP.Pattern.frame pat).length=2*pat.length+1 := by
  induction pat with
  | nil => rfl
  | cons a p ih => simp [MerkleTree.MTP.Pattern.frame,ih];omega

private theorem sum_cap (ps : List Pat) (M : ℕ) (h : ∀ a∈ps,a.length≤M) :
    (ps.map List.length).sum≤ps.length*M := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [Nat.succ_mul];omega

theorem enc_count (p : Params) (Q D : ℕ) :
    pcount (scan (boundedEnc p Q D)) ≤ 5*((Q+1)*(4*Q+2*D+3))+9*(Q+1)+1 := by
  apply (scan_cost _).trans
  have hc : (candidates p Q).length ≤ Q+1 := (List.length_filter_le ..).trans_eq (List.length_range)
  have hs := sum_cap (boundedEnc p Q D) (4*Q+2*D+3) (by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    have hnq := List.mem_range.mp (List.mem_filter.mp hn).1
    simp [shape,tuple,frame_len];omega)
  simp only [boundedEnc,List.length_map] at *
  gcongr
  exact hs.trans (Nat.mul_le_mul_right _ hc)

theorem dec_count (Q D : ℕ) :
    pcount (scan (decPatterns Q D)) ≤ 5*((Q+1)*(2*Q+2*D+2))+9*(Q+1)+1 := by
  apply (scan_cost _).trans
  have hs := sum_cap (decPatterns Q D) (2*Q+2*D+2) (by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    have hnq := List.mem_range.mp hn
    simp [shape,tuple,frame_len];omega)
  simp only [decPatterns,List.length_map,List.length_range] at *
  omega

end Foundations.PKE.HeaderAdmission
