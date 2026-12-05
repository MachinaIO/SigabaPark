import Definitions.Def_Foundations_PKE_HybridCapped
import Definitions.Def_Foundations_HashSign_SClock

/-!
# Passing the public key to PKE forwarding routines

The actual public key may be shorter than the bound from key generation. A clocked
copy of the adversary therefore submits its input before simulation. The fourth
channel initializes the private state, the first two handle PKE queries and the
clock's unused channel returns the empty word.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo Cslib

abbrev Private := List Bool × History

def viewCap (p : Params) (impl : Impl sig) :=
  2 * (paramsWord p).length + 2 * (impl.machine Alg.keyGen).time + 2

theorem view_le (p : Params) (impl : Impl sig) (k : List Bool × List Bool)
    (hk : k ∈ (keyGen p impl).support) : (view p k.1).length ≤ viewCap p impl := by
  unfold keyGen out2 Impl.run at hk
  rw [PMF.map_comp, PMF.mem_support_map_iff] at hk
  obtain ⟨w, hw, rfl⟩ := hk
  have h := (ElGamalR.length_getD_decodeTuple (sig Alg.keyGen).outputs.length w).trans
    (ElGamalR.length_le_time_of_mem_run _ _ _ hw)
  simp [view, viewCap, ElGamalR.length_encodeTuple, Function.comp_def] at h ⊢
  omega

/-- The initialized store contains the public key decoded from the adversary's view. -/
noncomputable def readKey (x : List Bool) := (decodeTuple 2 x).getD 1 []

theorem readKey_view (p : Params) (pk : List Bool) : readKey (view p pk) = pk := by
  change (decodeTuple ([paramsWord p, pk].length) (encodeTuple [paramsWord p, pk])).getD 1 [] = _
  rw [decodeTuple_encodeTuple]; rfl

def attach {σ : Type} (pk : List Bool) (t : History × σ) : Private × σ := ((pk, t.1), t.2)

/-- The four-channel joint oracle used in the forwarding inliner. -/
noncomputable def joint {σ : Type} (p : Params) (impl : Impl sig) (j T : ℕ)
    (O : Fin 2 × List Bool → StateT σ PMF (List Bool)) :
    Fin 4 × List Bool → StateT (Private × σ) PMF (List Bool) := fun q s =>
  if h : q.1.val < 2 then
    (capped p impl s.1.1 j T O (⟨q.1.val, h⟩, q.2) (s.1.2, s.2)).map
      fun r => (r.1, attach s.1.1 r.2)
  else if q.1 = Fin.last 3 then
    PMF.pure ([], (readKey (q.2.take (viewCap p impl)), []), s.2)
  else PMF.pure ([], s)

theorem encAnswer_bound (p : Params) (impl : Impl sig) (pk q : List Bool) (b : Bool)
    (μ : PMF (List Bool)) (h : encAnswer p impl b pk q = some μ) (c : List Bool)
    (hc : c ∈ μ.support) : c.length ≤ cost impl + 1 := by
  have he : (impl.machine Alg.enc).time ≤ cost impl := by unfold cost; omega
  unfold encAnswer at h
  split at h
  · split at h
    · cases h
      exact (ElGamalR.length_out1_le impl Alg.enc _ _ c hc).trans (by omega)
    · cases h
  · cases h

theorem host_bound (p : Params) (impl : Impl sig) (pk sk : List Bool) (b : Bool)
    (q : Fin 2 × List Bool) (s : History) (r : List Bool × History)
    (hr : r ∈ (ccaOracle p impl true b pk sk q s).support) : r.1.length ≤ cost impl + 1 := by
  by_cases he : q.1 = encOp
  · unfold ccaOracle at hr
    simp only [he, ite_true] at hr
    split at hr
    · obtain rfl : r = ([], s) := by simpa using hr
      simp
    · split at hr
      next μ h =>
        rw [PMF.mem_support_map_iff] at hr
        obtain ⟨c, hc, rfl⟩ := hr
        exact encAnswer_bound p impl pk q.2 b μ h c hc
      next =>
        obtain rfl : r = ([], s) := by simpa using hr
        simp
  · apply reply_length p impl pk sk 0 q s r
    simpa only [ccaOracle, hybOracle, he, ite_false] using hr

theorem capped_answer {σ : Type} (p : Params) (impl : Impl sig) (pk : List Bool) (j T : ℕ)
    (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (hO : ∀ q s r, r ∈ (O q s).support → r.1.length ≤ cost impl + 1)
    (q : Fin 2 × List Bool) (s : History × σ) (r : List Bool × History × σ)
    (hr : r ∈ (capped p impl pk j T O q s).support) : r.1.length ≤ cost impl + 1 := by
  obtain ⟨cs, t⟩ := s
  simp only [capped, handler] at hr
  split at hr
  · split at hr
    · split at hr
      · split at hr
        · rw [PMF.mem_support_map_iff] at hr
          obtain ⟨x, hx, rfl⟩ := hr
          exact hO q t x hx
        · obtain rfl : r = ([], cs, t) := by simpa using hr
          simp
      · split at hr
        next μ h =>
          rw [PMF.mem_support_map_iff] at hr
          obtain ⟨c, hc, rfl⟩ := hr
          exact encAnswer_bound p impl pk _ _ μ h c hc
        next =>
          obtain rfl : r = ([], cs, t) := by simpa using hr
          simp
    · split at hr
      · obtain rfl : r = ([], cs, t) := by simpa using hr
        simp
      · rw [PMF.mem_support_map_iff] at hr
        obtain ⟨x, hx, rfl⟩ := hr
        exact hO q t x hx
  · obtain rfl : r = ([], cs, t) := by simpa using hr
    simp

/-- Clock and submit before the inlined run. -/
noncomputable def driver (p : Params) (impl : Impl sig) (A : Machine 2) : Machine 4 :=
  InSubmit.submit (HashSignS.clk A A.time (cost impl + 1)) (viewCap p impl)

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

theorem driver_law (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ)
    (pk sk : List Bool) (b : Bool) (hx : (view p pk).length ≤ viewCap p impl) :
    (driver p impl A).runWith (joint p impl j A.time (ccaOracle p impl true b pk sk))
        (view p pk) (([], []), []) =
      (A.runWith (handler p impl pk j (ccaOracle p impl true b pk sk)) (view p pk) ([], [])).map
        (fun r => (r.1, attach pk r.2)) := by
  let O := ccaOracle p impl true b pk sk
  let J := joint p impl j A.time O
  let x := view p pk
  have hinit : J (Fin.last 3, x) (([], []), []) = PMF.pure ([], (pk, []), []) := by
    simp [J, joint, x, Fin.last, List.take_of_length_le hx, readKey_view]
  change (driver p impl A).runWith J x _ = _
  rw [driver, InSubmit.runWith_submit_le _ _ J _ hx _ (fun r _ => HashSignS.halts_clk A A.time (cost impl + 1) _ x r.2),
    hinit, PMF.pure_bind, HashSignS.runWith_clk, ← run_capped]
  let H := capped p impl pk j A.time O
  let Hcut : Fin 2 × List Bool → StateT (History × History) PMF (List Bool) :=
    fun q t => (H (q.1, q.2.take (A.time + 1)) t).map fun r => (r.1.take (cost impl + 1), r.2)
  have heq : A.runWith Hcut x ([], []) = A.runWith H x ([], []) := by
    apply agree_calls
    intro q hq
    funext s
    simp only [Hcut, List.take_of_length_le (by omega : q.2.length ≤ A.time + 1)]
    conv_rhs => rw [← PMF.map_id (H q s)]
    apply Cslib.Probability.PMF.map_congr_on_support
    intro r hr
    simp [List.take_of_length_le (capped_answer p impl pk j A.time O (host_bound p impl pk sk b) q s r hr)]
  rw [← heq]
  refine OneShot.runWith_relabel Hcut (HashSignS.cutO A.time (cost impl + 1)
    (fun q => J (q.1.castSucc, q.2))) (attach pk) ?_ (A.machine.runOracle A.time x) ([], [])
  intro q t
  have hq : q.1.val ≤ 1 := by omega
  simp [hq, HashSignS.cutO, J, joint, attach, Hcut, H, PMF.map_comp, Function.comp_def]

end Foundations.PKE.HybridRelay
