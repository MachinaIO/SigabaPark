import Definitions.Def_Foundations_PKEHeaderInlining
import Definitions.Def_Foundations_PKE_HybridInitRoutine

/-! The header relay setup channel. The initial encoded replay index begins
with a fixed delimiter, so the existing clocked public-key parser produces
the exact empty-log state on every raw setup input. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo Cslib AuthenticatedHeader HeaderRelay HeaderReplay

def storeCap (D T C Q : ℕ) :=
  2*(1+T*(2*(2*C+2*D+2)+1))+2*(T*(2*C+1))+2*Q+3

theorem fit_store (D T C Q : ℕ) (s : Word × Log) (hs : invariant D T C Q s) :
    (stateWord s).length≤storeCap D T C Q := by
  obtain ⟨hpk,hlen,hz⟩ := hs
  have pairs := HybridRelay.log_length_le (s.2.map entry) (2*C+2*D+2) (by
    intro a ha
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1,h2⟩ := hz z h
    simp [entry,ElGamalR.length_encodeTuple];omega)
  have cs := HybridRelay.log_length_le (s.2.map Prod.fst) C (by
    intro a ha
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp ha
    exact (hz z h).1)
  simp only [List.length_map] at pairs cs
  have hp := pairs.trans (Nat.mul_le_mul_right _ hlen)
  have hc := cs.trans (Nat.mul_le_mul_right _ hlen)
  simp [stateWord,storeCap,pairLog,cipherLog,ElGamalR.length_encodeTuple]
  simp [ElGamalR.length_encodeTuple] at hp hc
  omega

def setupCap (D T C Q : ℕ) := storeCap D T C Q+Q+1

noncomputable def setup (M : Machine) (D T C Q : ℕ) :=
  HybridRelay.initRoutine M 0 Q (setupCap D T C Q)

theorem setup_runs {S : Type} (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool)
    (O : Fin 2 × Word → StateT S PMF Word) (w : Word) (s : Word × Log)
    (hw : w.length≤Q) (hs : invariant D T C Q s) :
    Relay.FwdRuns O (setup M D T C Q) (Inline.layout w [] (stateWord s))
      (fun t => (joint p D T single O (Fin.last 3,w) (s,t)).map fun r =>
        (Inline.layout w r.1 (stateWord r.2.1),r.2.2)) := by
  have h := HybridRelay.initRoutine_law O M 0 Q (setupCap D T C Q) w (stateWord s)
    ((fit_store D T C Q s hs).trans (by unfold setupCap;omega)) (by unfold setupCap;omega)
  simp only [List.take_of_length_le (by omega : w.length≤Q+1)] at h
  have eq (pk : Word) : HybridRelay.stateWord 0 (pk,[]) = stateWord (pk,[]) := by
    simp [HybridRelay.stateWord,HybridRelay.schedule,stateWord,pairLog,cipherLog,encodeTuple]
  simpa only [joint,dispatch,Fin.lastCases_last,PMF.pure_map,setup,eq] using h

end Foundations.PKE.HeaderDriver
