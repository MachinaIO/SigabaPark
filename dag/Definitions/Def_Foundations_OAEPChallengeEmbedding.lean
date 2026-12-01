import Definitions.Def_Foundations_OAEPImageSampler

/-! Deferred sampling of the externally supplied image at one adaptive
challenge slot. The final observation retains both the target image and
the complete client journal, even if the slot was never reached. -/
namespace Foundations.OAEPChallengeEmbedding
open SigabaNeo Cslib ROM OAEPGuardedGame
inductive Slot where
  | wait (remaining : ℕ)
  | used (target : Word)

def after : Slot → Word → Slot
  | .wait 0,y => .used y
  | .wait (n+1),_ => .wait n
  | .used y,_ => .used y

def next : Option ℕ → Option ℕ
  | some (n+1) => some n
  | _ => none

noncomputable def draw (μ : PMF Word) {S : Type} (st : Slot × S) : PMF (Option ℕ × Word × S) :=
  match st.1 with
  | .wait n => μ.map fun t => (some n,t,st.2)
  | .used t => PMF.pure (none,t,st.2)

noncomputable def localPort {S : Type} (μ : PMF Word)
    (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (q : Fin 3 × Word) (st : Slot × S) :=
  if accept q st.2 then μ.map fun y => (y,after st.1 y,save y st.2)
  else (other q st.2).map fun z => (z.1,st.1,z.2)

noncomputable def suppliedPort {S : Type} (μ : PMF Word)
    (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (q : Fin 3 × Word) (st : Option ℕ × Word × S) :=
  if accept q st.2.2 then
    (if st.1=some 0 then PMF.pure st.2.1 else μ).map fun y => (y,next st.1,st.2.1,save y st.2.2)
  else (other q st.2.2).map fun z => (z.1,st.1,st.2.1,z.2)

theorem one {S : Type} (μ : PMF Word) (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (q : Fin 3 × Word) (st : Slot × S) :
    ((localPort μ accept save other q st).bind fun z => (draw μ z.2).map (z.1,·)) =
    (draw μ st).bind (suppliedPort μ accept save other q) := by
  obtain ⟨s,v⟩ := st
  cases s with
  | used y => by_cases ok : accept q v <;> simp [ok,draw,localPort,suppliedPort,after,next,PMF.map,PMF.bind_bind,Function.comp_def]
  | wait n =>
    cases n with
    | zero =>
      by_cases ok : accept q v
      · simp [ok,draw,localPort,suppliedPort,after,next,PMF.map,PMF.bind_bind,Function.comp_def]
      · simp [ok,draw,localPort,suppliedPort,PMF.map,PMF.bind_bind]
        apply PMF.bind_comm
    | succ n =>
      by_cases ok : accept q v <;>
        simp [ok,draw,localPort,suppliedPort,after,next,PMF.map,PMF.bind_bind,Function.comp_def] <;>
        apply PMF.bind_comm

theorem embedding {S : Type} (D : Trapdoor) (pk sk : Word)
    (key : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (A : Machine 3) (input : Word) (j : ℕ) (s : S) :
    let μ := (OAEPImageSampler.machine D).run (OAEPImageSampler.packet pk)
    ((A.runWith (localPort μ accept save other) input (.wait j,s)).bind
      fun z => (draw μ z.2).map (z.1,·)) =
      ((TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).bind fun target =>
        A.runWith (suppliedPort μ accept save other) input (some j,target,s) := by
  intro μ
  have eq := ProbOracleComp.runWith_simulation _ _ (draw μ) (one μ accept save other)
    (A.machine.runOracle A.time input) (Slot.wait j,s)
  rw [←OAEPImageSampler.law D pk sk key]
  exact eq.trans (by simp [draw,μ,PMF.bind_map,Function.comp_def,Machine.runWith])
end Foundations.OAEPChallengeEmbedding
