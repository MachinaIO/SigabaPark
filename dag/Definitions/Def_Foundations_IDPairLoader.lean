import Definitions.Def_Foundations_IDReplayController
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
/-! # Two-tape loader for saved coins and virtual source input -/
namespace Foundations.IDPairLoader
open Turing MultiTapeTM
abbrev W := List Bool
def reader : InputReader Bool Bool where
  q₀ := false
  step
    | false,true => (some true,none)
    | false,false => (none,none)
    | true,b => (some false,some b)
theorem read_frame (w tail : W) : reader.read false (frame w ++ tail)=(w,(frame w).length) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [frame_cons,List.cons_append,List.cons_append,reader.read_cons_of_some (q':=true) _ rfl,
      reader.read_cons_of_some (q':=false) _ rfl,ih]
    simp [reader]
noncomputable def loader :=
  ((appendRead reader (0:Fin 2)).seq (appendRead reader (1:Fin 2))).seq (rewindInputOn 2 Bool)
def outer (b x : W) := frame b ++ frame x
private theorem one (pre w tail : W) (i : Fin 2) (ss : Fin 2 → W) (hi : ss i=[]) :
    TransformsWordsAt (appendRead reader i) (pre++frame w++tail) (pre.length+1)
      (pre.length+1+(frame w).length) ss (Function.update ss i w) [] (5+(frame w).length+w.length) (w.length+3) := by
  let x := pre++frame w++tail
  let p : Fin (x.length+2) := ⟨pre.length+1,by simp [x]⟩
  have rd : reader.read reader.q₀ (x.drop (p.val-1))=(w,(frame w).length) := by
    simpa [reader,p,x,List.append_assoc] using read_frame w tail
  have hh := transformsTapesAt_appendRead reader i x p (by simp [p]) []
  dsimp only at hh
  rw [rd] at hh
  apply TransformsWordsAt.mono (hh.wordsAt (fun q e => ⟨rfl,e,hi⟩) ?_)
  · simp;omega
  · simp
  · intro q q' v e _ H
    simpa [p] using H
theorem prepares (b x : W) :
    TransformsTapes loader (fun inp ws => inp=outer b x ∧ ws=fun _ => [])
      (fun _ _ ws e => ws=Fin.append (fun _ : Fin 0 => ([]:W)) ![b,x] ∧ e=[])
      (10*((outer b x).length+1)) (10*((outer b x).length+1)) := by
  let zero : Fin 2 → W := fun _ => []
  have a := one [] b (frame x) 0 zero rfl
  have bb := one (frame b) x [] 1 (Function.update zero 0 b) (by simp [zero])
  simp only [List.nil_append,List.length_nil,Nat.zero_add,List.append_nil] at a bb
  rw [Nat.add_comm 1 (frame b).length] at a
  have both := a.seq bb
  have rev := (transformsTapesAt_rewindInput (k:=2) (outer b x)).wordsAt
    (p:=(frame b).length+1+(frame x).length) (p':=1)
    (ws:=Function.update (Function.update zero 0 b) 1 x)
    (ws':=Function.update (Function.update zero 0 b) 1 x) (e:=[])
    (fun _ _ => rfl) (by rintro _ _ _ _ _ ⟨rfl,rfl,rfl⟩; simp)
  have total := both.seq rev
  have closed := total.transformsTapes (by intro _ _ _ p _ _ h;exact Fin.ext (by simpa using h.2.1))
  apply closed.imp
  · rintro _ _ ⟨rfl,rfl⟩;exact ⟨rfl,by simp,rfl⟩
  · rintro _ _ _ _ _ ⟨_,_,rfl,rfl⟩
    exact ⟨by funext j;fin_cases j <;> rfl,rfl⟩
  all_goals simp [outer];omega
end Foundations.IDPairLoader
