import Definitions.Def_Foundations_FeistelSinglePort

namespace Foundations.FeistelSingleChallenger
open SigabaNeo Cslib NonceSealTape FeistelSinglePort

noncomputable def ports (T R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (i : Fin 3) :=
  if i=j then pass T R F else localPort T R F i

noncomputable def clock (T R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) :=
  ∑ i,(ports T R F j i).time

def cap (R : ℕ) (F : Fin 3 → Machine) := R+∑ i,(F i).time

noncomputable def machine (R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3) :=
  InlineFwd.fwdMachine (ports A.time R F j) A [] (clock A.time R F j) (cap R F)

noncomputable def factor (T R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) :=
  InlineFwd.fwdFactor0 (ports T R F j) (clock T R F j) (cap R F) 0 * InlineFwd.wsFactor 0

theorem cost (R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3) :
    (machine R F j A).cost≤factor A.time R F j*A.cost := InlineFwd.cost_fwdMachine_le ..

noncomputable def mixed {σ : Type} (F : Fin 3 → Machine) (j : Fin 3) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 3 × W) (s : σ) : PMF (W × σ) :=
  if q.1=j then O (0,q.2) s else ((F q.1).run q.2).map (fun w => (w,s))

theorem run {σ : Type} (R : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3)
    (O : Fin 1 × W → StateT σ PMF W) (hr : ∀ q s z,z∈(O (0,q) s).support → z.1.length≤R) (x : W) (s : σ) :
    (machine R F j A).runWith O x s=A.runWith (mixed F j O) x s := by
  let joint := fun (q : Fin 3 × W) (p : Unit × σ) => ((mixed F j O) q p.2).map (fun z => (z.1,(),z.2))
  rw [machine,InlineFwd.runWith_fwdMachine (ports A.time R F j) A [] (clock A.time R F j) (cap R F)
    O (fun _ : Unit => []) (fun _ => True) joint (slot _)
    (by intro o q d hq _
        by_cases e : o=j
        · subst o
          simpa [ports,joint,mixed,PMF.map_comp,Function.comp_def] using pass_law O A.time R F q hq (hr q)
        · simpa [ports,joint,mixed,e,PMF.map_comp,Function.comp_def] using local_law o O A.time R F q hq)
    (by intro o q d st _ _ z hz
        obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        refine ⟨trivial,?_⟩
        by_cases e : o=j
        · simp only [mixed,e,ite_true] at ha
          exact (hr _ _ _ ha).trans (Nat.le_add_right ..)
        · simp only [mixed,e,ite_false] at ha
          obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
          exact (ElGamalM.length_le_time_of_mem (F o) q w hw).trans ((slot (fun i => (F i).time) o).trans (Nat.le_add_left ..)))
    () trivial rfl]
  exact ProbOracleComp.runWith_map_state joint (mixed F j O) Prod.snd
    (fun q s => by simp only [joint,PMF.map_comp,Function.comp_def];exact PMF.map_id _) _ ((),s)

end Foundations.FeistelSingleChallenger
