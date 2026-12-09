import Definitions.Def_Foundations_ParallelTagFold

/-! # Native parallel block query schedules allowing repeated masked addresses -/
namespace Foundations.ParallelTagSchedule
open PRFOutputBlocks
open SigabaNeo Turing Cslib MRoutine Schedule

def limit (p : PRF.Params) (t : ℕ) := t*p.outLen + 2*p.inLen + 2*p.outLen + 2
noncomputable def routine (p : PRF.Params) (t : ℕ) (e : Fin t → (Fin p.inLen → Bool)) :=
  handler (limit p t) p.outLen (List.ofFn fun i => PRF.funWord (e i))
noncomputable def fetch (q : PRG.Params) (A : Machine) :=
  QFetchU.machine [] q.outLen ((Single.before q).andThenLin A)
noncomputable def red (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t → (Fin p.inLen → Bool)) (A : Machine) :=
  let h := routine p t e
  InlineFwd.fwdMachine (fun _ : Fin 1 => h) (fetch (params s p t) A) [] h.time (t*p.outLen)

noncomputable def factor (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t → (Fin p.inLen → Bool)) :=
  let h := routine p t e
  1 + (InlineFwd.fwdFactor0 (fun _ : Fin 1 => h) h.time (t*p.outLen) 0 * InlineFwd.wsFactor 0) *
    (QFetchU.factor 0 0 (t*p.outLen) * (500000*Single.beforeCost (params s p t)))

theorem red_cost (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t → (Fin p.inLen → Bool)) (A : Machine) :
    (red s p t e A).cost ≤ factor s p t e * A.cost := by
  let h := routine p t e
  let q := params s p t
  have hc : ((Single.before q).andThenLin A).cost ≤ 500000*Single.beforeCost q*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Single.before_cost _)))
  have hf := (QFetchU.machine_cost [] q.outLen ((Single.before q).andThenLin A)).trans (Nat.mul_le_mul_left _ hc)
  have hr := (InlineFwd.cost_fwdMachine_le (fun _ : Fin 1 => h) (fetch q A) [] h.time (t*p.outLen)).trans
    (Nat.mul_le_mul_left _ hf)
  unfold red factor
  apply hr.trans
  change _ * (_ * (_ * A.cost)) ≤ (1 + _ * (_ * _))*A.cost
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.le_add_left .. 

open PRFOutputBlocks.Reduction (good collect_bound)
theorem machine_run (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t → (Fin p.inLen → Bool)) (A : Machine)
    (g : Word → PMF Word) (hg : good p g) (input : Word := PRF.paramsWord p) :
    (red s p t e A).runWith (PRF.evalOracle p.inLen g) input () =
      ((collect p g (List.ofFn fun i => PRF.funWord (e i))).bind fun y => A.run (PRG.challengeWord (params s p t) y)).map (·,()) := by
  let G := collect p g (List.ofFn fun i => PRF.funWord (e i))
  let joint : Fin 1 × Word → StateT (Unit × Unit) PMF Word := fun _ st => G.map (·,st)
  let O := PRF.evalOracle p.inLen g
  have hx : ∀ x ∈ (List.ofFn fun i => PRF.funWord (e i)), x.length = p.inLen := by
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact PRF.funWord_length _
  have hlen : ∀ z ∈ G.support, z.length ≤ t*p.outLen := fun z hz => by
    simpa [List.length_ofFn] using collect_bound p g hg (List.ofFn fun i => PRF.funWord (e i)) hx z hz
  let h := routine p t e
  have hhandler (q : Word) :
      Relay.FwdRuns O h (Inline.layout q [] []) fun u =>
        (joint (0,q) ((),u)).map fun r => (Inline.layout q r.1 [],r.2.2) := by
    have hqs (x : Word) (hx' : x ∈ (List.ofFn fun i => PRF.funWord (e i))) : (question x p.outLen).length ≤ limit p t := by
      simp [question,limit,SigabaNeo.Tape.Prog.length_frame,hx x hx'];omega
    have hh := runs (limit p t) p.outLen (List.ofFn fun i => PRF.funWord (e i)) (by unfold limit;omega) hqs
    have hp := fwdRuns_of_sruns O h.machine h.time hh (state q [])
      ⟨q,[],rfl,by simp [limit];omega⟩
    rw [EtMR.layout_G]
    change Relay.FwdRuns O h (state q []) _
    have eta (v : H) : fwdF v.machine v.time = v := by cases v; unfold fwdF; congr <;> apply Subsingleton.elim
    rw [eta] at hp
    convert hp using 1
    funext u
    cases u
    rw [program_law _ _ hg _ hx]
    simp [joint,G,state,EtMR.layout_G,PMF.map_comp,Function.comp_def]
  have hJ (o : Fin 1) (q : Word) (st u : Unit) (r : Word × Unit × Unit)
      (hr : r ∈ (joint (o,q) (st,u)).support) : True ∧ r.1.length ≤ t*p.outLen := by
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ⟨trivial,hlen z hz⟩
  rw [red,InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ : Unit => []) (fun _ => True)
    joint (fun _ => le_rfl) (fun _ q _ _ _ => hhandler q) (fun o q st u _ _ => hJ o q st u) () trivial rfl]
  rw [fetch,QFetchU.machine_law [] (params s p t).outLen joint ((Single.before (params s p t)).andThenLin A) ((),()) (fun r hr => (hJ (Fin.last 0) [] () () r hr).2)]
  simp only [joint,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  rw [LamportR.runWith_closed,Machine.run_andThenLin,Single.before_run _ _ (hlen _ hy),PMF.pure_bind,PMF.map_comp]
  rfl


end Foundations.ParallelTagSchedule
