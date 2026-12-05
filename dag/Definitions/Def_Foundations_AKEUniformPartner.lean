import Definitions.Def_Foundations_AKEExperiment
import Definitions.Def_Foundations_SigChallengeIDLaws

/-! # One uniform partner function for all attacker clocks
The book places its partner function before the universal adversary quantifier.
A concrete machine has a fixed clock, so a family must realize one and the
same classifier on all logs fitting its public input budget, with a uniform
polynomial cost. The selected budget depends only on the public transcript.
-/
namespace Foundations.AKEUniformPartner
open SigabaNeo Cslib AKEPartner AKEExperiment

def clocked (p : Partner) (K D T : ℕ) : Partner :=
  ⟨{p.machine with time:=K*(T+1)^D},p.deterministic⟩

structure Family where
  classify : W → Class
  base : Partner
  factor : ℕ
  degree : ℕ
  law : ∀ T w, w.length≤T → ((clocked base factor degree T).machine.run w).map classification=PMF.pure (classify w)

def Family.code (F : Family) (T : ℕ) := clocked F.base F.factor F.degree T

theorem cost (F : Family) (T : ℕ) :
    (F.code T).machine.cost=F.factor*(T+1)^F.degree+F.base.machine.descLen := by rfl

theorem index_bound (p : Partner) (w out : W) (j : ℕ) (ho : out∈(p.machine.run w).support)
    (hc : classification out=connected j) : j<p.machine.time := by
  have hl := MLoop.length_le_time_of_mem_run _ _ _ ho
  cases out with
  | nil => contradiction
  | cons b rest =>
    cases b
    · have eq : (rest.takeWhile id).length=j := Option.some.inj (Option.some.inj hc)
      have h := (List.takeWhile_prefix (l:=rest) id).length_le
      simp only [List.length_cons] at hl
      omega
    · cases rest <;> simp [classification,fresh,vulnerable,connected] at hc

noncomputable def finishWith {S : Type} (d : Driver S) (K : PMF W) (m : Mode) (rs : List Record)
    (r : Event × S) (i : Finish) (c : Class) :=
  (effective K m (d.exposure r.2) rs i (d.clock r.2) c).map fun key =>
    (encodeResult r.1.output i.peer key,r.2,⟨i,c,key⟩::rs)

noncomputable def operation {S : Type} (d : Driver S) (F : Family) (K : PMF W) (m : Mode)
    (ideal : Bool) (q : Fin 7 × W) (st : S × List Record) :=
  (d.step q st.1).bind fun r =>
    match r.1.finished with
    | none => PMF.pure (r.1.output,r.2,st.2)
    | some i => if ideal then finishWith d K m st.2 r i (F.classify (d.publicLog r.2))
      else PMF.pure (encodeResult r.1.output i.peer (some i.actual),r.2,st.2)

theorem realize_finish {S : Type} (d : Driver S) (F : Family) (K : PMF W) (m : Mode)
    (rs : List Record) (r : Event × S) (i : Finish) (T : ℕ) (fits : (d.publicLog r.2).length≤T) :
    (((F.code T).machine.run (d.publicLog r.2)).bind fun w => finishWith d K m rs r i (classification w)) =
      finishWith d K m rs r i (F.classify (d.publicLog r.2)) := by
  have eq := F.law T (d.publicLog r.2) fits
  simpa only [PMF.bind_map,PMF.pure_bind,Function.comp_def,Family.code] using congrArg (fun law => PMF.bind law (finishWith d K m rs r i)) eq

theorem step {S : Type} (d : Driver S) (F : Family) (K : PMF W) (m : Mode) (ideal : Bool)
    (q : Fin 7 × W) (st : S × List Record) (T : ℕ)
    (budget : ∀ r∈(d.step q st.1).support, (d.publicLog r.2).length≤T) :
    deliver d (F.code T) K m ideal q st=operation d F K m ideal q st := by
  unfold deliver operation
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  cases h : r.1.finished with
  | none => rfl
  | some i =>
    cases ideal
    · rfl
    · exact realize_finish d F K m st.2 r i T (budget r hr)

end Foundations.AKEUniformPartner
