import Definitions.Def_Foundations_PKEHeaderDriverGame

/-! Private-state and answer bounds for all four forwarding channels. These
hold for every bounded raw request, including malformed setup requests and
otherwise unreachable sequences of setup and fetching calls. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib AuthenticatedHeader HeaderRelay
theorem host_length (src : Params) (I : Impl sig) (single b : Bool) (pk sk : Word)
    (q : Fin 2 × Word) (s : List Word) (r) (hr : r∈(ccaOracle src I single b pk sk q s).support) :
    r.1.length ≤ cost I + 1 := by
  by_cases h : q.1=encOp
  · simp only [ccaOracle,h,ite_true] at hr
    split at hr
    · obtain rfl : r=([],s) := by simpa using hr
      simp
    · split at hr
      · next μ he =>
          obtain ⟨c,hh,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          exact HybridRelay.encAnswer_bound src I pk _ b μ he _ hh
      · obtain rfl : r=([],s) := by simpa using hr
        simp
  · apply HybridRelay.reply_length src I pk sk 0 q s r
    simpa only [ccaOracle,hybOracle,h,ite_false] using hr

theorem unpack_len (p : Params) (d w : Word) : (unpack p d w).length ≤ max 1 w.length := by
  cases w with
  | nil => simp [unpack,encResult]
  | cons b z => cases b <;> simp [unpack,encResult] <;> split <;> simp <;> omega

theorem answer {S : Type} (p : Params) (D T C : ℕ) (single : Bool) (O : Fin 2 × Word → StateT S PMF Word)
    (hO : ∀ q s,∀ r∈(O q s).support,r.1.length≤C) (q : Fin 2 × Word) (s : Log × S) (r)
    (hr : r∈(capped p D T O single q s).support) : r.1.length≤C+1 := by
  unfold capped handler at hr
  repeat' first | split at hr | (rw [PMF.mem_support_pure_iff] at hr;subst r;simp [encResult])
  all_goals obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  · exact (hO _ _ a ha).trans (by omega)
  · exact (unpack_len ..).trans (max_le (by omega) ((hO _ _ a ha).trans (by omega)))

def invariant (D T C Q : ℕ) (s : Word × Log) := s.1.length≤Q ∧ bounded D T C s.2

def replyCap (p : Params) (Q C : ℕ) := C+1+2*(paramsWord p).length+2*Q+2

theorem step_bound {S : Type} (p : Params) (D T C Q : ℕ) (single : Bool) (O : Fin 2 × Word → StateT S PMF Word)
    (hO : ∀ q t,∀ r∈(O q t).support,r.1.length≤C) (o : Fin 4) (w : Word) (hw : w.length≤Q)
    (s : Word × Log) (hs : invariant D T C Q s) (t : S) (r)
    (hr : r∈(joint p D T single O (o,w) (s,t)).support) :
    invariant D T C Q r.2.1 ∧ r.1.length≤replyCap p Q C := by
  induction o using Fin.lastCases with
  | last =>
    simp only [joint,dispatch,Fin.lastCases_last,PMF.mem_support_pure_iff] at hr
    subst r
    refine ⟨⟨(SchnorrID.length_getD_decodeTuple_le 2 1 w).trans hw,by simp [bounded]⟩,by simp⟩
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [joint,dispatch,Fin.lastCases_castSucc,Fin.lastCases_last,PMF.mem_support_pure_iff] at hr
      subst r
      refine ⟨hs,?_⟩
      have := hs.1
      simp [view,ElGamalR.length_encodeTuple,replyCap]
      omega
    | cast i =>
      simp only [joint,dispatch,Fin.lastCases_castSucc] at hr
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨⟨hs.1,cap_preserves p D T C O single (fun w => hO (encOp,w)) _ _ hs.2 a ha⟩,
        (answer p D T C single O hO _ _ a ha).trans (by unfold replyCap;omega)⟩

end Foundations.PKE.HeaderDriver
