import Definitions.Def_Foundations_SealedTagSigningGate
import Definitions.Def_Foundations_KeyedMachineRelay
import Definitions.Def_Foundations_OneAssociatedHostLaw

/-! Inline a runtime message selector into an adaptive machine talking to a stateful signer. -/
namespace Foundations.SealedTagOnlineSigning
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
abbrev W := List Bool
noncomputable def oracle {σ : Type} (M : Machine) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (s : σ) :=
  (M.run q.2).bind fun a => O (0,a) s
noncomputable def inline (M : Machine) (R : ℕ) (A : Machine 1) := KeyedMachineRelay.reduction M A M.time R
theorem faithful {σ : Type} (M : Machine) (det : M.Deterministic) (R : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (cap : ∀ q u z,z∈(O (0,q) u).support → z.1.length≤R) (x : W) (s : σ) :
    (inline M R A).cost≤KeyedMachineRelay.overhead M A.time M.time R*A.cost ∧
    (inline M R A).runWith O x s=A.runWith (oracle M O) x s := by
  choose e he using run_pure_of_det M det
  obtain ⟨cost,h⟩ := KeyedMachineRelay.law M e A M.time R (fun q _ => he q)
    (fun q _ => MLoop.length_le_time_of_mem_run M q _ (by rw [he];simp)) O (fun q => cap (e q)) x s
  refine ⟨cost,h.trans ?_⟩
  have st := Relay.runWith_stateMap (oracle M O) (EncodedPRFForward.joined O e) (fun u => ((),u))
    (fun q u => by simp [oracle,he,EncodedPRFForward.joined]) (A.machine.runOracle A.time x) s
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _
theorem parse_det (ins : List (Fin 42)) (P : Prog 42) (cf : P.CoinFree) (B N : ℕ) :
    (parseM ins P B N).Deterministic := by
  apply Kit.deterministic_machineC (.prog (parseP ins P B))
  exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,cf⟩
noncomputable def machine (p : MAC.Params) (B j R : ℕ) (A : Machine 1) :=
  inline (SealedTagSigningGate.machine p B j) R A
theorem signing (p : MAC.Params) (I : Impl MAC.sig) (k : W) (B j : ℕ)
    (A : Machine 1) (x : W) (log : List (W × W)) :
    let M := SealedTagSigningGate.machine p B j
    let R := (I.machine MAC.Alg.sign).time
    (machine p B j R A).cost≤KeyedMachineRelay.overhead M A.time M.time R*A.cost ∧
    (machine p B j R A).runWith (MAC.signOracle p I k) x log=A.runWith (oracle M (MAC.signOracle p I k)) x log := by
  exact faithful _ (parse_det _ _ (SealedTagSigningGate.shape p j).2 _ _) _ _ _ (OneAssociatedHostLaw.replies p I k) x log
theorem transition (p : MAC.Params) (I : Impl MAC.sig) (k : W) (B j : ℕ)
    (m : W) (rs : SealedTagOneSignature.History) (hm : m.length≤B) (hs : rs.length≤B) (log : List (W × W)) :
    oracle (SealedTagSigningGate.machine p B j) (MAC.signOracle p I k) (0,encodeTuple [m,SealedTagAppendTape.tally rs]) log =
      if MAC.IsMsg p m ∧ rs.length=j then (MAC.sign p I k m).map (fun t => (t,log++[(m,t)])) else PMF.pure ([],log) := by
  rw [oracle,SealedTagSigningGate.law p B j m rs hm hs,PMF.pure_bind]
  split
  · rename_i h
    simp [MAC.signOracle,h.1]
  · exact SealedTagSigningGate.neutral ..
end Foundations.SealedTagOnlineSigning
