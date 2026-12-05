import Definitions.Def_Foundations_MachineRoutine
import Definitions.Def_Foundations_ThresholdOracleDriver

/-! # Compiled input and output channels for the threshold oracle driver -/
namespace Foundations.ThresholdForwardBoundary
open SigabaNeo Cslib Turing MRoutine
abbrev Word := List Bool

def wires (m : ℕ) (init : Bool) : Fin 3 ↪ Fin (m+4) where
  toFun i := ⟨if i.val=1 then 0 else if i.val=0 then (if init then 2 else 1) else 3,by split_ifs <;> omega⟩
  inj' := by
    intro i j e
    have h := congrArg Fin.val e
    fin_cases i <;> fin_cases j <;> cases init <;> simp_all

noncomputable def prefixPort (ops m L : ℕ) (init : Bool) :=
  fwdF (takePhase (Op:=Fin ops) L (wires m init)) (takeTime L)

theorem prefix_clock (ops m L : ℕ) (init : Bool) :
    (prefixPort ops m L init).time=3*L+11 := by change takeTime L=_; unfold takeTime;omega

theorem prefix_states (ops m L : ℕ) (init : Bool) :
    Fintype.card (prefixPort ops m L init).State=2*L+10 :=
  (states_fwdF ..).trans (natCard_takePhase L)

theorem runs {ops m : ℕ} {τ : Type} (O : Fin ops × Word → StateT τ PMF Word)
    (L : ℕ) (init : Bool) (q st : Word) (empty : init=true → st=[]) :
    Relay.FwdRuns O (prefixPort ops m L init) (Inline.layout q [] st)
      (fun u => PMF.pure (if init then Inline.layout q [] (q.take (L+1))
                           else Inline.layout q (q.take (L+1)) st,u)) := by
  let words := Inline.layout (m:=m+1) q [] st
  have h := srunsTake (Op:=Fin ops) L (wires m init)
  have copy := fwdRuns_of_sruns O _ _ h words (by
    cases init <;> simp [words,wires,tOut,Inline.layout,empty])
  simp only [ProbOracleComp.runWith_pure] at copy
  unfold prefixPort
  apply Eq.mp (congrArg (Relay.FwdRuns O _ words) ?_) copy
  funext u
  apply congrArg PMF.pure
  refine Prod.ext ?_ rfl
  have hin : words ((wires m init) tIn)=q := rfl
  rw [hin]
  cases init
  · change Function.update words (1 : Fin (m+4)) _ = Inline.layout q _ st
    funext i
    by_cases h : i=1
    · subst i; simp [Inline.layout]
    · rw [Function.update_of_ne h]
      have hi : i.val ≠ 1 := fun e => h (Fin.ext e)
      simp only [words,Inline.layout,hi,ite_false]
  · change Function.update words (2 : Fin (m+4)) _ = Inline.layout q [] _
    funext i
    by_cases h : i=2
    · subst i; simp [Inline.layout,Nat.mod_eq_of_lt (show 2<m+1+3 by omega)]
    · rw [Function.update_of_ne h]
      have hi : i.val ≠ 2 := fun e => h (Fin.ext e)
      simp only [words,Inline.layout,hi,ite_false]

theorem accept_prefix (out : Word) : out.take 2=[true] ↔ out=[true] := by
  cases out with
  | nil => simp
  | cons a t => cases t <;> simp

end Foundations.ThresholdForwardBoundary
