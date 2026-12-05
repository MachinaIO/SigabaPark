import Definitions.Def_Foundations_IDMarkedResume
/-! # Coupling the private marked-slot registers to the four-channel public game
The external challenger retains its complete state. All nonselected verifier
states are the projections of the local slot bank. -/
namespace Foundations.IDMarkedCoupling
open SigabaNeo Cslib IDHostCircuit IDNormalSlot IDMarkedResume
def rows {r h : ℕ} (keep : W → W) (j : Fin r) (b : Bool) (ss : Fin r → Slot h) :=
  Function.update (fun i => view keep b (ss i)) j ({} : ID.GameState)
def project {τ : Type} {r h : ℕ} (keep : W → W) (j : Fin r) (v : IDSessionResume.State r h × τ) :=
  (v.1.1.1.1,rows keep j v.1.1.1.1 v.1.1.1.2,v.2)
private theorem beginRows {r h : ℕ} (keep : W → W) (j : Fin r) (b : Bool) (ss : Fin r → Slot h) :
    Function.update (fun i => IDRepeatedHost.beginSlot (rows keep j b ss i)) j {}=rows keep j true ss := by
  funext i;by_cases e : i=j
  · simp [rows,e]
  · simp only [rows,Function.update_of_ne e];cases ss i <;> rfl
private theorem writeRows {r h : ℕ} (keep : W → W) (j i : Fin r) (ne : i≠j) (ss : Fin r → Slot h) (v : Slot h) :
    Function.update (rows keep j true ss) i (view keep true v)=rows keep j true (Function.update ss i v) := by
  funext k;by_cases a : k=i <;> by_cases b : k=j <;> simp_all [rows,Function.update_apply]
private theorem idx {r : ℕ} (j i : Fin r) : unary j=unary i ↔ i=j := by
  constructor
  · intro e;apply Fin.ext;symm;simpa [unary] using congrArg List.length e
  · rintro rfl;rfl
theorem step {τ : Type} {r h : ℕ} (keep : W → W) (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk : W)
    (g : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep g) (O : Fin 4 × W → StateT τ PMF W)
    (q : Fin 4 × W) (s : IDSessionResume.State r h × τ) :
    IDRepeatedHost.publicHost O j p I vk q (project keep j s)=
      (host j g O q s).map fun a => (a.1,project keep j a.2) := by
  obtain ⟨⟨⟨⟨b,ss⟩,ts⟩,log⟩,u⟩ := s
  obtain ⟨o,q⟩ := q
  unfold host request IDStateRouter.req IDRequestRoute.target IDRepeatedHost.publicHost
  dsimp only [project]
  by_cases z : o=0
  · subst o
    cases b <;> simp [IDSessionResume.next,forwarded,project,PMF.map_comp,Function.comp_def,PMF.map_const] <;> exact (PMF.map_const ..).symm
  by_cases z1 : o=1
  · subst o;simp [forwarded,project,beginRows,PMF.map_comp,Function.comp_def]
  simp only [z,z1,ite_false]
  cases b
  · simp [IDSessionResume.next,z,z1,project,PMF.map_comp,Function.comp_def,PMF.map_const] <;> exact (PMF.map_const ..).symm
  · simp only [ite_true]
    cases e : IDRepeatedHost.readSlot (r:=r) q with
    | none => simp [IDSessionResume.next,z,z1,e,project,PMF.map_comp,Function.comp_def,PMF.map_const] <;> exact (PMF.map_const ..).symm
    | some v =>
      obtain ⟨i,w⟩ := v
      by_cases sel : i=j
      · subst i
        by_cases op : o=2
        · subst o;simp [forwarded,project,PMF.map_comp,Function.comp_def]
        · have last : o=3 := by omega
          subst o;simp [forwarded,project,PMF.map_comp,Function.comp_def]
      · simp only [Option.bind_some,idx,if_neg sel]
        have row : rows keep j true ss i=view keep true (ss i) := Function.update_of_ne sel ..
        have check := simulation p I vk [] keep g laws (ss i) (decide (o=2)) w
        simp only [decide_eq_true_eq] at check
        rw [row,check]
        by_cases op : o=2
        · cases st : ss i <;> simp [op,z,z1,call,IDSessionResume.next,e,st,PMF.map_comp,PMF.map_const,
            Function.comp_def,project,writeRows _ _ _ sel,openReply,sel]
          all_goals rw [Function.update_eq_self_iff.mpr st.symm];exact (PMF.map_const ..).symm
        · simp [op,z,z1,call,IDSessionResume.next,e,PMF.map_comp,PMF.map_const,Function.comp_def,project,writeRows _ _ _ sel,sel] <;> exact (PMF.map_const ..).symm
theorem run {τ : Type} {r h : ℕ} (keep : W → W) (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk : W)
    (g : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep g) (O : Fin 4 × W → StateT τ PMF W)
    (A : Machine 4) (x : W) (s : IDSessionResume.State r h × τ) :
    A.runWith (IDRepeatedHost.publicHost O j p I vk) x (project keep j s)=
      (A.runWith (host j g O) x s).map fun a => (a.1,project keep j a.2) :=
  SchnorrID.runWith_stateMap_inv _ _ (project keep j) (fun _ => True)
    (fun q s _ => step keep j p I vk g laws O q s) (fun _ _ _ _ _ => trivial) (A.machine.runOracle A.time x) s trivial
end Foundations.IDMarkedCoupling
