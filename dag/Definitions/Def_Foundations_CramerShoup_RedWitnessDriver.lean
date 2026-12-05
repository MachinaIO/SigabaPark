import Definitions.Def_Foundations_CramerShoup_RedQueryBound
import Definitions.Def_Foundations_CramerShoup_RedDriver
import Definitions.Def_Foundations_PKE_HybridDriverCost
import Definitions.Def_Foundations_CramerShoup_RedJointCost

/-! # Returning the TCR witness even when the adversary times out

The source clock forwards the parameter-bounded query prefix. Its final channel
reads the private witness independently of the adversary's output. The wrapper
clock therefore contributes a factor independent of the adversary's clock.
-/
namespace Foundations.CSM.WitnessDriver
open SigabaNeo Cslib
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)
abbrev Word := List Bool

noncomputable def core (A : Machine 2) : Machine 4 :=
  OutQ.outQuery (HashSignS.clk A (inspectCap C) (nn C)) (pairLen C)

noncomputable def driver (A : Machine 2) : Machine 6 :=
  InSubmit.submit (QFetchU.machine [] (redViewLen C) (core C A)) (TCRHash.paramsWord C.pH).length

noncomputable def coreOracle {S : Type} (O : Fin 2 × Word → StateT S PMF Word) (get : S → Word) :
    Fin 4 × Word → StateT S PMF Word := fun (o,w) =>
  Fin.lastCases (fun s => PMF.pure (get s,s))
    (fun i => Fin.lastCases (fun s => PMF.pure ([],s)) (fun j => O (j,w)) i) o

noncomputable def cut {S : Type} (O : Fin 2 × Word → StateT S PMF Word) :
    Fin 2 × Word → StateT S PMF Word := fun (op,w) s =>
  (O (op,w.take (inspectCap C+1)) s).map fun r => (r.1.take (nn C),r.2)

theorem run_core {S : Type} (O : Fin 2 × Word → StateT S PMF Word) (get : S → Word)
    (hg : ∀ s, (get s).length ≤ pairLen C) (A : Machine 2) (x : Word) (s : S) :
    (core C A).runWith (coreOracle O get) x s =
      (A.runWith (cut C O) x s).map fun r => (get r.2,r.2) := by
  let G := fun q : Fin 3 × Word => coreOracle O get (q.1.castSucc,q.2)
  have hf : HashSignS.cutO (inspectCap C) (nn C) G = cut C O := by
    funext ⟨o,w⟩ a
    simp [HashSignS.cutO,G,coreOracle,cut]
  rw [core,OutQ.runWith_outQuery _ _ _ _ _ (HashSignS.halts_clk A (inspectCap C) (nn C) G x s)
    (by intro w a r hr; simp only [coreOracle,Fin.lastCases_last,PMF.mem_support_pure_iff] at hr
        subst r; exact hg a),HashSignS.runWith_clk]
  change ((A.runWith (HashSignS.cutO _ _ G) x s).bind _) = _
  simp only [hf,coreOracle,Fin.lastCases_last]
  exact PMF.bind_pure_comp _ _

noncomputable def oracle {S : Type} (O : Fin 2 × Word → StateT S PMF Word)
    (get view : S → Word) (setup : Word → S → PMF S) : Fin 6 × Word → StateT S PMF Word := fun (o,w) =>
  Fin.lastCases (fun s => (setup w s).map fun z => ([],z))
    (fun i => Fin.lastCases (fun s => PMF.pure (view s,s)) (fun j => coreOracle O get (j,w)) i) o

theorem run_driver {S : Type} (O : Fin 2 × Word → StateT S PMF Word)
    (get view : S → Word) (setup : Word → S → PMF S) (hg : ∀ s, (get s).length ≤ pairLen C)
    (s₀ : S)
    (hv : ∀ s ∈ (setup (TCRHash.paramsWord C.pH) s₀).support, (view s).length ≤ redViewLen C)
    (A : Machine 2) :
    (driver C A).runWith (oracle O get view setup) (TCRHash.paramsWord C.pH) s₀ =
      (setup (TCRHash.paramsWord C.pH) s₀).bind fun s =>
        (A.runWith (cut C O) (view s) s).map fun r => (get r.2,r.2) := by
  rw [driver,InSubmit.runWith_submit _ _ _ _ rfl]
  simp only [oracle,Fin.lastCases_last,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro s hs
  simp only [Function.comp_apply]
  rw [QFetchU.machine_law]
  · change (PMF.pure (view s,s)).bind (fun r => (core C A).runWith _ r.1 r.2) = _
    rw [PMF.pure_bind]
    simpa only [Fin.lastCases_castSucc] using run_core C O get hg A (view s) s
  · intro r hr
    change r ∈ (PMF.pure (view s,s)).support at hr
    rw [PMF.mem_support_pure_iff] at hr
    subst r
    exact hv s hs

theorem core_cost (t : ℕ) (A : Machine 2) :
    (core C A).cost ≤ (32768*X C t+29) *
      (HashSignS.factK 2 3 PKE.HybridRelay.clockC * (32768*X C t)^20) * A.cost := by
  have hn := nn_le C t
  have hi := inspectCap_le C
  have hx := one_le_X C t
  have hb : Nb C ≤ nn C := by unfold nn; omega
  have hp : pairLen C ≤ nn C := by unfold pairLen nn Nb Sz; omega
  have h := PKE.HybridRelay.clock_factor (inspectCap C) (nn C) (32768*X C t) (by omega) (by omega) hn
  apply (OutQ.cost_outQuery_le _ _).trans
  apply (Nat.mul_le_mul_left _ (HashSignS.cost_clk_le A _ _)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h)

theorem uniform_cost : ∃ K d : ℕ, ∀ C t (A : Machine 2), (driver C A).cost ≤ K * X C t^d * A.cost := by
  let k := HashSignS.factK 2 3 PKE.HybridRelay.clockC
  refine ⟨10000*400000000*32797*(k*32768^20),24,?_⟩
  intro C t A
  have hn := Nb_le C t
  have hx := one_le_X C t
  have hq : (TCRHash.paramsWord C.pH).length ≤ Nb C := by change (pwH C).length ≤ _; unfold Nb Sz; omega
  have hv : redViewLen C ≤ Nb C := by unfold redViewLen Nb Sz; omega
  have h0 : InSubmit.subFactor (TCRHash.paramsWord C.pH).length ≤ 10000*X C t := by unfold InSubmit.subFactor; omega
  have h1 : QFetchU.factor 4 0 (redViewLen C) ≤ 400000000*X C t^2 := by
    unfold QFetchU.factor
    have h2 : 0+redViewLen C+3 ≤ 10000*X C t := by omega
    have h3 : 7+(0+redViewLen C+3) ≤ 10000*X C t := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 h2) h3
    have := Nat.one_le_pow 2 _ hx
    nlinarith
  have h4 : 32768*X C t+29 ≤ 32797*X C t := by omega
  have h5 := core_cost C t A
  change _ ≤ _ * (k * _) * A.cost at h5
  calc
    _ ≤ InSubmit.subFactor _ * (QFetchU.machine [] (redViewLen C) (core C A)).cost := InSubmit.cost_submit_le _ _
    _ ≤ _ := Nat.mul_le_mul h0 (QFetchU.machine_cost _ _ _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h5)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)))
    _ = _ := by ring

theorem inlined_cost :
    ∃ K d : ℕ, ∀ C t k Q L Y (A : Machine 2)
      (H : Fin 6 → Relay.FwdRoutine (42+MRoutine.mTapes (HashSignS.padM k)+3) 1),
      1 ≤ Y → 3^k ≤ Y → (∀ o, Fintype.card (H o).State ≤ 1000000*Y^2) →
      Q ≤ 1000000*Y^2 → L ≤ Y →
      (InlineFwd.fwdMachine H (driver C A) [] Q L).cost ≤ K * Y^20 * X C t^d * A.cost := by
  obtain ⟨K,d,hd⟩ := uniform_cost
  refine ⟨RedJointCost.factorFor 6 1*K,d,?_⟩
  intro C t k Q L Y A H hY hk hs hc hl
  have hf := RedJointCost.factorFor_le H Q L Y hY hk hs hc hl
  apply (InlineFwd.cost_fwdMachine_le H (driver C A) [] Q L).trans
  exact (Nat.mul_le_mul hf (hd C t A)).trans_eq (by ring)

end Foundations.CSM.WitnessDriver
