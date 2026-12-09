import Definitions.Def_Foundations_GeneralLamportRedCanonical

/-! Counting the branches in the malformed-candidate recognizer. Each pair of
lengths gives one two-field bit pattern of linear length. -/
namespace Foundations.GeneralLamport.Native.Candidate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open MerkleTree.MTP.Pattern PKE.HeaderAdmission

theorem frame_size (p : Pat) : (MerkleTree.MTP.Pattern.frame p).length=2*p.length+1 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [MerkleTree.MTP.Pattern.frame,ih];omega

theorem sum_le (ps : List Pat) (M : ℕ) (h : ∀ p∈ps,p.length≤M) :
    (ps.map List.length).sum≤ps.length*M := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have := ih (fun z hz => h z (.tail _ hz))
    have := h p (.head ..)
    simp [Nat.succ_mul];omega

theorem num_le (a : Config) : (pats a).length ≤ (a.v+1)*(width a+1) := by
  let ls := (List.range (a.v+1)).filter (fun l => decide (l∈a.q.msgLens))
  have num (zs : List ℕ) : (zs.flatMap (fun l => (List.range (width a+1)).map fun s => shape [l,s])).length =
      zs.length*(width a+1) := by
    induction zs with
    | nil => simp
    | cons l zs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  have H := (List.length_filter_le (fun l => decide (l∈a.q.msgLens)) (List.range (a.v+1))).trans_eq List.length_range
  exact (num ls).le.trans (Nat.mul_le_mul_right _ H)

def scanBound (a : Config) := 5*((a.v+1)*(width a+1)*(2*a.v+2*width a+2))+9*((a.v+1)*(width a+1))+1
theorem count_le (a : Config) : (PKE.HeaderAdmission.scan (pats a)).pcount≤scanBound a := by
  have he := sum_le (pats a) (2*a.v+2*width a+2) (by
    intro p hp
    obtain ⟨l,hl,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have h₁ := List.mem_range.mp (List.mem_filter.mp hl).1
    have h₂ := List.mem_range.mp hs
    simp [shape,MerkleTree.MTP.Pattern.tuple,frame_size];omega)
  have hs := he.trans (Nat.mul_le_mul_right _ (num_le a))
  apply (scan_cost _).trans;unfold scanBound;gcongr;exact num_le a

theorem program_count (a : Config) : (program a).pcount≤scanBound a+(fallback a).length+3 := by
  have h := count_le a
  simp [program,pcount,pcount_putW];omega

end Foundations.GeneralLamport.Native.Candidate
