import Definitions.Def_Foundations_SigmaActiveFiveGame
import Definitions.Def_Foundations_PKE_OneCCAtoCCA

/-! A finite prover bank can freeze local calls after T allocations. A
clock-T adversary cannot issue a further request after reaching the cap. -/
namespace Foundations.SigmaActiveFiveCap
open SigabaNeo Cslib SigmaActiveFive SigmaActiveFiveGame
noncomputable def capped (T : ℕ) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (q : Fin 5 × W) (s : ID.GameState) :=
  if q.1.val<2 ∧ T≤s.provers.length then PMF.pure ([],s) else active p I vk sk q s
noncomputable def proc (T : ℕ) (p : ID.Params) (I : Impl ID.sig) (sk : W) : Proc := fun i q s =>
  if T≤(unpack s.2).length then PMF.pure ([],s) else localP p I sk i q s

theorem grows (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 5 × W) (s : ID.GameState)
    (z : W × ID.GameState) (hz : z∈(active p I vk sk q s).support) : z.2.provers.length≤s.provers.length+1 := by
  unfold active ID.oracle at hz
  all_goals repeat' split at hz
  all_goals first
    | obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;simp
    | obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;simp

theorem agrees (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (A : Machine 5) (w : W) :
    A.runWith (active p I vk sk) w {} = A.runWith (capped A.time p I vk sk) w {} := by
  have raw := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w).1
  have cost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ A.time :=
    raw.of_le (fun q => by rcases q with _|_ <;> simp)
  exact PKE.runWith_congr_budget _ _ (fun s : ID.GameState => s.provers.length) A.time
    (fun q s h => by simp [capped,Nat.not_le.mpr h]) (grows p I vk sk) cost {} (by simp)

theorem step (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (T : ℕ) (q : Fin 5 × W)
    (s : ID.GameState) (hs : IDRelayGame.Good s) :
    joint (proc T p I sk) (IDRelayGame.replyLimit I M) (SchnorrID.odir p I vk sk) q (keep s)=
      (capped T p I vk sk q s).map fun r => (r.1,keep r.2) := by
  obtain ⟨i,w⟩ := q
  have localEq (i : Fin 2) : proc T p I sk i w (keep s).1=
      (if T≤s.provers.length then PMF.pure ([],(keep s).1) else localP p I sk i w (keep s).1) := by
    simp only [proc,keep,decode]
  fin_cases i
  · change ((proc T p I sk 0 w (keep s).1).map _) = _
    rw [localEq]
    have orig := SigmaActiveFiveGame.step p I M vk sk (0,w) s hs
    by_cases h : T≤s.provers.length
    · simp [h,capped]
    · simpa [joint,h,capped] using orig
  · change ((proc T p I sk 1 w (keep s).1).map _) = _
    rw [localEq]
    have orig := SigmaActiveFiveGame.step p I M vk sk (1,w) s hs
    by_cases h : T≤s.provers.length
    · simp [h,capped]
    · simpa [joint,h,capped] using orig
  · change joint _ _ _ (2,w) _=(capped T p I vk sk (2,w) s).map _
    simpa [joint,capped] using SigmaActiveFiveGame.step p I M vk sk (2,w) s hs
  · change joint _ _ _ (3,w) _=(capped T p I vk sk (3,w) s).map _
    simpa [joint,capped] using SigmaActiveFiveGame.step p I M vk sk (3,w) s hs
  · change joint _ _ _ (4,w) _=(capped T p I vk sk (4,w) s).map _
    simpa [joint,capped] using SigmaActiveFiveGame.step p I M vk sk (4,w) s hs

theorem projected (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (A : Machine 5) (w : W) :
    (A.runWith (joint (proc A.time p I sk) (IDRelayGame.replyLimit I M) (SchnorrID.odir p I vk sk)) w (keep {})).map
      (fun r => (r.1,r.2.2.won)) =
    ((A.runWith (active p I vk sk) w {}).map fun r => (r.1,r.2.won)) := by
  rw [agrees]
  have inv (q) (s) (hs : IDRelayGame.Good s) (r) (hr : r∈(capped A.time p I vk sk q s).support) :
      IDRelayGame.Good r.2 := by
    unfold capped at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;exact hs
    · exact invariant p I M vk sk q s hs r hr
  have sim := SchnorrID.runWith_stateMap_inv (capped A.time p I vk sk) _ keep IDRelayGame.Good
    (fun q s hs => step p I M vk sk A.time q s hs) inv (A.machine.runOracle A.time w) {} rfl
  change ((ProbOracleComp.runWith _ _ (keep {})).map _) = _
  rw [sim,PMF.map_comp];rfl
end Foundations.SigmaActiveFiveCap
