import Definitions.Def_Foundations_CramerShoup_Scan

/-! # Candidate ciphertext fields -/
namespace Foundations.CSM
variable (C : CramerShoup.Comp)
def rawV (ct : List Bool) := (scan (Nb C) ct).1
def rawW (ct : List Bool) := (scan (Nb C) (scan (Nb C) ct).2).1
def rawC (ct : List Bool) := (scan (Nb C) (scan (Nb C) (scan (Nb C) (scan (Nb C) ct).2).2).2).1.take C.ctLen

theorem raw_lengths (ct : List Bool) :
    (rawV C ct).length ≤ ct.length ∧ (rawW C ct).length ≤ ct.length ∧ (rawC C ct).length ≤ C.ctLen :=
  ⟨(scan_length _ _).1,(scan_length _ _).1.trans (scan_length _ _).2,by simp [rawC]⟩

end Foundations.CSM
