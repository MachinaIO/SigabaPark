import Definitions.Def_Foundations_RejectionFrozen
import Definitions.Def_Foundations_PKE_HybridDriverCost

/-! Boneh–Shoup Theorem 9.1, pp. 363–365. Clock the source machine and
redirect its output to a final query. The final handler retrieves the frozen
ciphertext even if the source timed out. The driver's auxiliary channels
are internal to the reduction. -/

namespace Foundations.RejectionCIDriver
open SigabaNeo Cslib RejectionGuess RejectionFrozen AuthenticatedRejection

noncomputable def machine (A : Machine 2) (L : ℕ) : Machine 4 :=
  OutQ.outQuery (HashSignS.clk A A.time L) A.time

noncomputable def host {σ : Type} (T : ℕ) (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) :
    Fin 4 × W → StateT (Private × σ) PMF W := fun (o,w) =>
  Fin.lastCases (fun s => PMF.pure (((result s.1).getD []).take T,s))
    (fun a => Fin.lastCases (fun s => PMF.pure ([],s)) (fun i => relay p one b O (i,w)) a) o

theorem relay_length {σ : Type} (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (L : ℕ) (hL : 1 ≤ L)
    (hc : ∀ q u r, r ∈ (O q u).support → r.1.length ≤ L)
    (q : Q) (s : Private × σ) (r : W × Private × σ)
    (hr : r ∈ (relay p one b O q s).support) : r.1.length ≤ L := by
  obtain ⟨⟨cs,j⟩,u⟩ := s
  cases j with
  | inr c => simpa [relay] using congrArg (fun z : W × Private × σ => z.1.length ≤ L)
                (show r = ([],(cs,.inr c),u) by simpa [relay] using hr) |>.mpr (Nat.zero_le L)
  | inl j =>
    simp only [relay] at hr
    split at hr
    · split at hr
      · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
      · split at hr
        · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
        · rw [PMF.mem_support_map_iff] at hr
          obtain ⟨z,hz,rfl⟩ := hr
          exact hc _ _ z hz
    · cases j <;> simp only at hr
      all_goals rw [PMF.mem_support_pure_iff] at hr; subst r
      · simp
      · unfold RejectionRouter.rejectWord; split <;> simp_all

private theorem agree_calls {σ : Type} (A : Machine 2) (x : List Bool)
    (O O' : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (h : ∀ q, q.2.length ≤ A.time → O q = O' q) (s : σ) : A.runWith O x s = A.runWith O' x s := by
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).2
  unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
  apply congrFun
  generalize hpr : A.machine.runOracle A.time x = pr at *
  clear hpr
  let O₁ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) O
  let O₂ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) O'
  change OracleComp.interpret O₁ pr = OracleComp.interpret O₂ pr
  induction pr with
  | pure a => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hb
    change OracleComp.interpret O₁ (OracleComp.query q >>= cont) =
      OracleComp.interpret O₂ (OracleComp.query q >>= cont)
    rw [OracleComp.interpret_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_query]
    have he : O₁ q = O₂ q := by cases q with
                               | inl _ => rfl
                               | inr q => exact h q hq
    rw [he]
    exact congrArg _ (funext fun i => ih i (hcont i))

theorem run {σ : Type} (A : Machine 2) (L : ℕ) (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (hL : 1 ≤ L)
    (hc : ∀ q u r, r ∈ (O q u).support → r.1.length ≤ L)
    (x : W) (cs : History) (j : ℕ) (u : σ) :
    ((machine A L).runWith (host A.time p one b O) x ((cs,.inl j),u)).map
      (fun r => (r.1,r.2.2)) =
      (ProbOracleComp.runWith O (picker p one b (A.machine.runOracle A.time x) cs j) u).map
        (fun r => ((r.1.getD []).take A.time,r.2)) := by
  let H := host A.time p one b O
  let G := fun q : Fin 3 × W => H (q.1.castSucc,q.2)
  have hcut : A.runWith (HashSignS.cutO A.time L G) x ((cs,.inl j),u) =
      A.runWith (relay p one b O) x ((cs,.inl j),u) := by
    apply agree_calls
    intro q hq
    funext s
    simp only [HashSignS.cutO,G,H,host,Fin.lastCases_castSucc,List.take_of_length_le (by omega : q.2.length ≤ A.time+1)]
    conv_rhs => rw [← PMF.map_id (relay p one b O q s)]
    apply Cslib.Probability.PMF.map_congr_on_support
    intro r hr
    rw [List.take_of_length_le (relay_length p one b O L hL hc q s r hr)]
    rfl
  rw [machine,OutQ.runWith_outQuery _ _ (host A.time p one b O) _ _ (HashSignS.halts_clk A A.time L G x _)
      (by intro w s r hr; simp only [host,Fin.lastCases_last,PMF.mem_support_pure_iff] at hr
          subst r; exact List.length_take_le ..),HashSignS.runWith_clk]
  rw [hcut, ← RejectionFrozen.equivalent]
  simp only [host,Fin.lastCases_last,PMF.bind_pure_comp,PMF.map_comp]
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

def factor (T L : ℕ) := (T+29) * (HashSignS.factK 2 3 PKE.HybridRelay.clockC * (T+L+1)^20)

theorem cost (A : Machine 2) (L : ℕ) : (machine A L).cost ≤ factor A.time L * A.cost := by
  have h := PKE.HybridRelay.clock_factor A.time L (A.time+L+1) (by omega) (by omega) (by omega)
  exact (OutQ.cost_outQuery_le _ _).trans ((Nat.mul_le_mul_left _ (HashSignS.cost_clk_le A _ _)).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)))

end Foundations.RejectionCIDriver
