import Definitions.Def_Foundations_RejectionCIFinal
import Definitions.Def_Foundations_RejectionCIScore

/-! Physical countdown, freezing and final extraction for Theorem 9.1.
The four driver channels are implemented by six-tape routines and inlined
into a two-channel machine. Only the two ordinary rejection-router channels
remain available to this machine. -/
namespace Foundations.RejectionCIWrapper
open SigabaNeo Cslib RejectionGuess RejectionCIPhase RejectionCIForward

def storeCap (Q j : ℕ) := max Q j + 1

noncomputable def joint {σ : Type} (T : ℕ) (O : Fin 2 × W → StateT σ PMF W) :
    Fin 4 × W → StateT (Phase × σ) PMF W := fun (o,q) (s,u) =>
  if h : o.val < 2 then
    let i : Fin 2 := ⟨o.val,h⟩
    let s' := updated (decide (i ≠ 0)) q s
    (O (i,if pending s' then q else []) u).map fun r =>
      (if pending s' then r.1 else [],s',r.2)
  else PMF.pure (if o = Fin.last 3 then (output s).take T else [],s,u)

noncomputable def handlers (T Q L B : ℕ) (o : Fin 4) : Relay.FwdRoutine (3+3) 2 :=
  if h : o.val < 2 then
    RejectionCIForward.routine (ops := 2) ⟨o.val,h⟩ (decide (o.val ≠ 0)) Q L B
  else RejectionCIFinal.routine (decide (o = Fin.last 3)) T B

noncomputable def limit (T Q L B : ℕ) :=
  max (max (RejectionCIForward.clock false Q L B) (RejectionCIForward.clock true Q L B))
    (RejectionCIFinal.clock T B)

noncomputable def machine (D : Machine 4) (T L j : ℕ) : Machine 2 :=
  let Q := D.time
  let B := storeCap Q j
  InlineFwd.fwdMachine (handlers T Q L B) D (word (.inl j)) (limit T Q L B) (max T L)

theorem stable (d : Bool) (q : W) (s : Phase) (Q j : ℕ)
    (hq : q.length ≤ Q) (hs : (word s).length ≤ storeCap Q j) :
    (word (updated d q s)).length ≤ storeCap Q j := by
  have h := Nat.le_max_left Q j
  rcases s with n | c
  · cases d <;> cases n <;> simp_all [updated,word,advance,storeCap] <;> omega
  · cases d <;> simpa [updated,word,advance] using hs

theorem run {σ : Type} (D : Machine 4) (T L j : ℕ) (O : Fin 2 × W → StateT σ PMF W)
    (hc : ∀ q u r, r ∈ (O q u).support → r.1.length ≤ L) (x : W) (u : σ) :
    (machine D T L j).runWith O x u =
      (D.runWith (joint T O) x (.inl j,u)).map (fun r => (r.1,r.2.2)) := by
  let Q := D.time
  let B := storeCap Q j
  have hQB : Q ≤ B := (Nat.le_max_left Q j).trans (Nat.le_succ _)
  apply InlineFwd.runWith_fwdMachine (handlers T Q L B) D _ (limit T Q L B) (max T L) O word
    (fun s => (word s).length ≤ B) (joint T O)
  · intro o
    fin_cases o <;> simp [handlers,limit,RejectionCIForward.routine,RejectionCIFinal.routine,
      MRoutine.seqQ,MRoutine.fwdF] <;> omega
  · intro o q s hq hs
    by_cases ho : o.val < 2
    · rw [handlers,dif_pos ho]
      convert RejectionCIForward.realizes O (ops := 2) ⟨o.val,ho⟩ (decide (o.val ≠ 0)) Q L B q s hq hs
        (fun req z r hr => hc _ z r hr) using 1
      funext z
      simp only [joint,dif_pos ho,PMF.map_comp]
      rfl
    · rw [handlers,dif_neg ho]
      convert RejectionCIFinal.realizes O (decide (o = Fin.last 3)) T B q s (hq.trans hQB) hs using 1
      funext z
      simp [joint,ho]
  · intro o q s u' hq hs r hr
    simp only [joint] at hr
    split at hr
    · rw [PMF.mem_support_map_iff] at hr
      obtain ⟨a,ha,rfl⟩ := hr
      refine ⟨stable _ q s Q j hq hs,?_⟩
      split <;> simp_all [le_max_of_le_right (hc _ _ _ ha)]
    · rw [PMF.mem_support_pure_iff] at hr; subst r
      refine ⟨hs,?_⟩
      split <;> simp [le_max_of_le_left (List.length_take_le ..)]
  · simp [word,B,storeCap]
  · rfl

noncomputable def factor (Q T L j : ℕ) :=
  let B := storeCap Q j
  InlineFwd.fwdFactor0 (handlers T Q L B) (limit T Q L B) (max T L) (j+1) * InlineFwd.wsFactor (j+1)

theorem cost (D : Machine 4) (T L j : ℕ) :
    (machine D T L j).cost ≤ factor D.time T L j * D.cost := by
  simpa [machine,factor,word] using InlineFwd.cost_fwdMachine_le
    (handlers T D.time L (storeCap D.time j)) D (word (.inl j))
    (limit T D.time L (storeCap D.time j)) (max T L)

end Foundations.RejectionCIWrapper
