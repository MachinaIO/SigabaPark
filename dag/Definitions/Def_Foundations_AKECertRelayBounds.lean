import Definitions.Def_Foundations_AKECertSigningRelay
import Definitions.Def_Foundations_RejectionBudget

/-! # Physical costs and journal space for the native CA registration relay
The signing response cap is the signing machine clock. Each accepted call
adds two frames to the private tape, so a call-count bound supplies the space
parameter for the next relay invocation.
-/
namespace Foundations.AKECertRelayBounds
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open AKEPartner AKEOneFlows AKECAOracle AKECertJournalPort AKECertSigningRelay

def finishCount (Q L : ℕ) := 5*Q+10*L+10

theorem resources {ops : ℕ} (op : Fin ops) (Q L B : ℕ) :
    (routine op Q L B).time ≤ RejectionForward.work (RejectionForward.prepCount Q L) (cap Q L B) +
      queryTime Q L + RejectionForward.work (finishCount Q L) (cap Q L B) ∧
    Fintype.card (routine op Q L B).State ≤ 60*(RejectionForward.prepCount Q L+finishCount Q L)+12 := by
  have hp := (RejectionForward.pcounts Q L B).1
  have hf : (finish Q L).pcount ≤ finishCount Q L := by
    simp [finish,finishCount,pcount,pcount_frmN];omega
  have lf := (shapes Q L).1
  constructor
  · change clock Q L B ≤ _
    unfold clock RejectionForward.work
    have p := timeBoundT_le_pcount _ (RejectionForward.prep_lf Q L) (fun _ => cap Q L B) (fun _ => le_refl _)
    have f := timeBoundT_le_pcount _ lf (fun _ => cap Q L B) (fun _ => le_refl _)
    rw [hp] at p
    exact Nat.add_le_add (Nat.add_le_add_right p _) (f.trans (Nat.mul_le_mul hf (by omega)))
  · rw [routine,states_seqQ]
    change (RejectionForward.prepare Q L).size+12+(finish Q L).size≤_
    have p := DHM.size_le_of_loopFree (RejectionForward.prep_lf Q L)
    have f := DHM.size_le_of_loopFree lf
    rw [hp] at p
    omega

def rowSpace (Q L : ℕ) := 2*(Q+L)+2

theorem journal_space (Q L : ℕ) (j : Journal)
    (bounded : ∀ r∈j,r.1.length≤Q ∧ r.2.length≤L) :
    (journal j).length ≤ j.length*rowSpace Q L := by
  induction j with
  | nil => simp [journal]
  | cons r j ih =>
    have h := bounded r (by simp)
    have tail := ih (fun s hs => bounded s (by simp [hs]))
    change (encodeTuple [r.1,r.2]++journal j).length≤_
    simp only [List.length_append,encodeTuple_cons,encodeTuple_nil,List.length_nil,
      MultiTapeTM.length_frame,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    unfold rowSpace at *
    omega

end Foundations.AKECertRelayBounds
