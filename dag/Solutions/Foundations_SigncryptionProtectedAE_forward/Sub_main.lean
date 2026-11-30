import Definitions.Def_Foundations_SigncryptionProtectedAE

open Foundations SigabaNeo SigabaNeo.Tape Cslib Turing SigncryptionProtectedAE RejectionForward MRoutine

/-- After ROM key replacement the six-tape routine forwards a protected encryption or decryption request, retains the complete answer and restores the private continuation. Its time and state bounds are uniform in the AE implementation and request bounds. -/
theorem solution (p : Cipher.Params) (E : Impl AE.sig) (single bit : Bool) (k : ROM.Word) (op : Fin 2)
    (Q B : ℕ) (q s : ROM.Word) (hq : q.length≤Q) (hs : s.length≤B) :
    let L := replyCap E
    let R := ThresholdForwardCall.routine op Q L B
    Relay.FwdRuns (AE.ccaOracle p E single bit k) R (Inline.layout (m:=3) q [] s)
      (fun l => (AE.ccaOracle p E single bit k (op,q) l).map fun y => (Inline.layout q y.1 s,y.2)) ∧
    R.time ≤ work (prepCount Q L) (cap Q L B) + queryTime Q L + work 3 (cap Q L B) ∧
    Fintype.card R.State ≤ 60*(prepCount Q L+3)+12 := by
  refine ⟨?_,ThresholdForwardCall.resources ..⟩
  convert ThresholdForwardCall.runs (AE.ccaOracle p E single bit k) op Q (replyCap E) B q s hq hs using 1
  funext l
  apply Cslib.Probability.PMF.map_congr_on_support
  intro y hy
  rw [List.take_of_length_le (hostLen _ _ _ _ _ _ _ _ hy)]
