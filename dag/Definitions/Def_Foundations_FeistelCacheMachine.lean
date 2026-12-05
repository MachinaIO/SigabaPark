import Definitions.Def_Foundations_FeistelCachePorts

namespace Foundations.FeistelCacheMachine
open SigabaNeo Cslib NonceSealTape FeistelCachePorts FeistelCacheKernels
open ROMKDF
noncomputable def clock (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) := ∑ i,(port T n F j i).time
noncomputable def machine (n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3) :=
  InlineFwd.fwdMachine (port A.time n F j) A (enc A.time ROM.empty) (clock A.time n F j) (FeistelSingleChallenger.cap n F)
noncomputable def factor (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) :=
  InlineFwd.fwdFactor0 (port T n F j) (clock T n F j) (FeistelSingleChallenger.cap n F) (enc T ROM.empty).length *
    InlineFwd.wsFactor (enc T ROM.empty).length
theorem cost (n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3) :
    (machine n F j A).cost≤factor A.time n F j*A.cost := InlineFwd.cost_fwdMachine_le ..

theorem run {σ : Type} (n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3) (O : Fin 1 × W → StateT σ PMF W)
    (hr : ∀ q s z,z∈(O (0,q) s).support → z.1.length≤n) (x : W) (s : σ) :
    (machine n F j A).runWith O x s=(A.runWith (joint A.time n F j O) x (ROM.empty,s)).map (fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O (enc A.time) (good A.time n) _ (FeistelSinglePort.slot _) _ _
    ROM.empty (BoundedHost.initial ..) rfl
  · intro o q st hq hs;exact route _ _ _ _ o O q st hq hs (hr q)
  · intro o q st t hq hs z hz
    by_cases e : o=j
    · simp only [joint,e,ite_true] at hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ⟨hs,(hr q t a ha).trans (Nat.le_add_right ..)⟩
    · simp only [joint,e,ite_false] at hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact local_bounds _ _ _ _ _ _ _ hs _ ha

noncomputable def full {σ : Type} (n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (O : Fin 1 × W → StateT σ PMF W)
    (a : Fin 3 × W) (s : ROM.State × σ) :=
  if a.1=j then (O (0,a.2) s.2).map fun z => (z.1,s.1,z.2)
  else if a.1<j then (ROM.hash (h n) true (addr n a.1 a.2) s.1).map fun z => (z.1,z.2,s.2)
  else ((F a.1).run a.2).map fun z => (z,s)

private theorem cutoff {ι α σ : Type} {sp : ι → Type} (c : ι → ℕ) (size : σ → ℕ) (T : ℕ)
    (U V : (i : ι) → StateT σ PMF (sp i))
    (eq : ∀ i s,size s<T+1 → U i s=V i s)
    (grow : ∀ i s z,z∈(V i s).support → size z.2 ≤ size s+c i)
    {P : OracleComp sp α} {k : ℕ} (hk : OracleComp.IsCostBounded c P k)
    (s : σ) (fit : size s+k≤T) :
    (OracleComp.interpret U P).run s=(OracleComp.interpret V P).run s := by
  induction hk generalizing s with
  | pure a k => rfl
  | liftBind i f m _ ih =>
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,Probability.PMF.monad_bind_eq_bind]
    rw [eq i s (by omega)]
    apply Probability.PMF.bind_congr_on_support
    intro z hz;exact ih z.1 z.2 (by have := grow i s z hz; omega)

theorem uncap {σ : Type} (n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (A : Machine 3) (O : Fin 1 × W → StateT σ PMF W)
    (x : W) (u : σ) :
    A.runWith (joint A.time n F j O) x (ROM.empty,u)=A.runWith (full n F j O) x (ROM.empty,u) := by
  let coins := fun k => StateT.lift (m:=PMF) (σ:=ROM.State × σ) (ProbComp.unifOracle k)
  let U := OracleComp.sumHandler coins (joint A.time n F j O)
  let V := OracleComp.sumHandler coins (full n F j O)
  apply cutoff (Sum.elim (fun _ => 0) (fun _ => 1)) (fun s : ROM.State × σ => s.1.publicLog.length)
    A.time U V _ _ (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1 _ (by simp [ROM.empty])
  · intro i s hs
    rcases i with k|⟨i,q⟩
    · rfl
    · by_cases e : i=j <;> by_cases l : i<j <;> simp [U,V,joint,full,localStep,transition,BoundedHost.hash,hs,e,l,PMF.map_comp,Function.comp_def]
  · intro i s z hz
    rcases i with k|⟨i,q⟩
    · change z∈((ProbComp.unifOracle k).map (·,s)).support at hz
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;simp
    · change z∈(full n F j O (i,q) s).support at hz
      simp only [full] at hz
      split at hz
      · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact Nat.le_succ _
      · split at hz
        · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
          change a.2.publicLog.length ≤ s.1.publicLog.length+1
          rw [ROM.hash_logged _ _ _ _ ha];rfl
        · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact Nat.le_succ _

end Foundations.FeistelCacheMachine
