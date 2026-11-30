import Definitions.Def_Foundations_Yao_AuthRedSeed
import Definitions.Def_Foundations_PKE_HybridDriverCost
import Definitions.Def_Foundations_ElGamal_Fetch

/-! Fetch the garbling parameters, simulate the source with its exact clock,
then send its output to a separate final channel whose handler sees the saved
state. Timing out in the source still invokes the final test. -/
namespace Foundations.Yao.AuthRedDriver
open SigabaNeo Cslib Garbling

abbrev W := List Bool
def limit (p : Params) (κ : ℕ) := stepReplyBound p κ + (paramsWord p).length
noncomputable def machine (p : Params) (κ : ℕ) (A : Machine 1) :=
  OutQ.outQuery (HashSignS.clk (Fetch.fetch A) A.time (limit p κ)) 1

noncomputable def oracle {S : Type} (pw : W) (O : Fin 1 × W → StateT S PMF W)
    (last : W → S → W) : Fin 4 × W → StateT S PMF W := fun (o,w) s =>
  if o = 0 then O (0,w) s else if o = 1 then PMF.pure (pw,s) else
    if o = 3 then PMF.pure (last w s,s) else PMF.pure ([],s)

private theorem agree {S : Type} (A : Machine 1) (x : W)
    (O O' : Fin 1 × W → StateT S PMF W) (h : ∀ q, q.2.length ≤ A.time → O q = O' q) (s : S) :
    A.runWith O x s = A.runWith O' x s := by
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
    obtain ⟨hq,hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hb
    change OracleComp.interpret O₁ (OracleComp.query q >>= cont) =
      OracleComp.interpret O₂ (OracleComp.query q >>= cont)
    rw [OracleComp.interpret_bind,OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.interpret_query]
    have he : O₁ q = O₂ q := by cases q with
                               | inl _ => rfl
                               | inr q => exact h q hq
    rw [he]
    exact congrArg _ (funext fun i => ih i (hcont i))

theorem run {S : Type} (p : Params) (κ : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT S PMF W)
    (last : W → S → W) (hl : ∀ q s r, r ∈ (O q s).support → r.1.length ≤ stepReplyBound p κ)
    (hb : ∀ w s, (last w s).length ≤ 1) (x : W) (s : S) :
    (machine p κ A).runWith (oracle (paramsWord p) O last) x s =
      (A.runWith O (paramsWord p) s).map fun r => (last r.1 r.2,r.2) := by
  let J := oracle (paramsWord p) O last
  let G := fun q : Fin 3 × W => J (q.1.castSucc,q.2)
  let K := HashSignS.cutO A.time (limit p κ) G
  have fetch : K (1,[]) s = PMF.pure (paramsWord p,s) := by
    simp [K,HashSignS.cutO,G,J,oracle,List.take_of_length_le (show (paramsWord p).length ≤ limit p κ by unfold limit;omega)]
  have green (w : W) (u : S) : J (Fin.last 3,w) u = PMF.pure (last w u,u) := by rfl
  have sim : A.runWith (fun q => K (q.1.castSucc,q.2)) (paramsWord p) s =
      A.runWith O (paramsWord p) s := by
    apply agree
    rintro ⟨i,w⟩ hw
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    funext t
    change PMF.map _ (O (0,w.take (A.time+1)) t) = _
    rw [List.take_of_length_le (by change w.length ≤ A.time at hw;omega : w.length ≤ A.time+1)]
    conv_rhs => rw [← PMF.map_id (O (0,w) t)]
    apply Probability.PMF.map_congr_on_support
    intro r hr
    have hh := hl (0,w) t r hr
    simp [List.take_of_length_le (show r.1.length ≤ limit p κ by unfold limit;omega)]
  change (OutQ.outQuery _ 1).runWith J x s = _
  rw [OutQ.runWith_outQuery _ _ J x s (HashSignS.halts_clk _ _ _ G x s)
    (by intro w u r hr;rw [green,PMF.mem_support_pure_iff] at hr;subst r; exact hb ..),
    HashSignS.runWith_clk,Fetch.runWith_fetch]
  change ((K (1,[]) s).bind _).bind _ = _
  rw [fetch,PMF.pure_bind]
  change (A.runWith (fun q => K (q.1.castSucc,q.2)) _ s).bind _ = _
  rw [sim]
  exact PMF.bind_pure_comp _ _

theorem cost (p : Params) (κ : ℕ) (A : Machine 1) : (machine p κ A).cost ≤
    30*(HashSignS.factK 2 3 PKE.HybridRelay.clockC*(A.time+limit p κ+1)^20)*(111*A.cost) := by
  have hf := PKE.HybridRelay.clock_factor A.time (limit p κ) (A.time+limit p κ+1)
    (by omega) (by omega) (by omega)
  exact (OutQ.cost_outQuery_le _ _).trans ((Nat.mul_le_mul_left 30
    ((HashSignS.cost_clk_le ..).trans (Nat.mul_le_mul hf (Fetch.cost_fetch_le A)))).trans_eq (by ring))

end Foundations.Yao.AuthRedDriver
