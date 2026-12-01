import Definitions.Def_Foundations_RejectionCIWrapper
import Definitions.Def_Foundations_RejectionCIDriver
import Definitions.Def_Foundations_FDHNativeRelay

/-! Capture the selected raw decryption request of a bounded two-channel
machine while preserving the external history, including at source timeout. -/
namespace Foundations.OneAssociatedFrozenDriver
open SigabaNeo Cslib RejectionCIPhase RejectionCIForward
abbrev W := List Bool
noncomputable def machine (A : Machine 2) (L j : ℕ) :=
  RejectionCIWrapper.machine (RejectionCIDriver.machine A L) A.time L j
noncomputable def channel {σ : Type} (O : Fin 2 × W → StateT σ PMF W)
    (q : Fin 2 × W) (st : Phase × σ) : PMF (W × Phase × σ) :=
  let s := updated (decide (q.1≠0)) q.2 st.1
  (O (q.1,if pending s then q.2 else []) st.2).map fun r => (if pending s then r.1 else [],s,r.2)

theorem law {σ : Type} (O : Fin 2 × W → StateT σ PMF W) (A : Machine 2) (L j : ℕ)
    (limit : ∀ q u r,r∈(O q u).support → r.1.length≤L) (x : W) (u : σ) :
    (machine A L j).runWith O x u =
      (A.runWith (channel O) x (.inl j,u)).map fun r => ((output r.2.1).take A.time,r.2.2) := by
  let H := RejectionCIWrapper.joint A.time O
  let G := fun q : Fin 3 × W => H (q.1.castSucc,q.2)
  have ordinary (q : Fin 2 × W) : G (q.1.castSucc,q.2)=channel O q := by
    obtain ⟨i,w⟩ := q
    fin_cases i <;> rfl
  have last (w : W) (st : Phase × σ) : H (Fin.last 3,w) st = PMF.pure ((output st.1).take A.time,st) := by
    rcases st with ⟨s,t⟩;rfl
  have raw : A.runWith (HashSignS.cutO A.time L G) x (.inl j,u)=A.runWith (channel O) x (.inl j,u) := by
    apply FDHNativeRelay.agree_calls
    intro q hq
    funext st
    simp only [HashSignS.cutO,List.take_of_length_le (by omega : q.2.length≤A.time+1),ordinary,channel,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro r hr
    cases e : pending (updated (decide (q.1≠0)) q.2 st.1) <;> simp [Function.comp_def,e,List.take_of_length_le (limit _ _ r hr)]
  rw [machine,RejectionCIWrapper.run _ _ _ _ O limit]
  change ((RejectionCIDriver.machine A L).runWith H x (.inl j,u)).map _=_
  rw [RejectionCIDriver.machine,OutQ.runWith_outQuery _ _ H _ _ (HashSignS.halts_clk A A.time L G x _)
    (by intro w st z hz; rw [last,PMF.mem_support_pure_iff] at hz;subst z;exact List.length_take_le ..)]
  change (((HashSignS.clk A A.time L).runWith G x (.inl j,u)).bind _).map _=_
  rw [HashSignS.runWith_clk,raw,PMF.map_bind]
  simp only [last,PMF.pure_map]
  exact PMF.bind_pure_comp _ _

theorem cost (A : Machine 2) (L j : ℕ) : (machine A L j).cost ≤
    RejectionCIWrapper.factor (RejectionCIDriver.machine A L).time A.time L j *
      RejectionCIDriver.factor A.time L * A.cost := by
  apply (RejectionCIWrapper.cost ..).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (RejectionCIDriver.cost A L)
end Foundations.OneAssociatedFrozenDriver
