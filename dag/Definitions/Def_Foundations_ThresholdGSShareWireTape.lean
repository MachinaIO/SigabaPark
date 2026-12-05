import Definitions.Def_Foundations_Lamport_Reduction
import Definitions.Def_Foundations_ThresholdGSProgrammedShares
import Definitions.Def_Foundations_Impl_RSAHashStages
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_OutQuery

/-! # Clocked share-statement preparation for §§22.3.6.1–22.3.6.2
The prover tape converts internal [witness,commitment,ephemeral,share] fields
to a proof query on [witness,[ephemeral,commitment,share]]. The verifier tape
constructs [parameters,[ephemeral,commitment,share],proof] for the combiner.
A native query wrapper submits the corrected bytes and retains the oracle state. -/
namespace Foundations.ThresholdGSShareWireTape
open SigabaNeo Cslib ROM RSAHashStages RSAHashWires ShamirRoot
open ThresholdGSProgrammedShares ThresholdGSPrintedRelation ROMProofQueryGame ThresholdElGamalFull
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

def proofExpr := tuple [.reg 0,tuple [.reg 2,.reg 1,.reg 3]]
def checkExpr := tuple [.reg 0,tuple [.reg 2,.reg 1,.reg 3],.reg 4]
noncomputable def prepare (a n : ℕ) := route [a,n,n,n] proofExpr
noncomputable def checker (p n π : ℕ) := route [p,n,n,n,π] checkExpr

theorem proof_packet (k u v w : Word) (n : ℕ) (hu : u.length=n) (hv : v.length=n) (hw : w.length=n) :
    (prepare k.length n).M.run (encodeTuple [k,u,v,w]) =
      PMF.pure (encodeTuple [k,encodeTuple [v,u,w]]) := by
  simpa [prepare,proofExpr,eval] using route_run [k.length,n,n,n] proofExpr [k,u,v,w] (by simp [*])

theorem check_packet (pw u v w π : Word) (n : ℕ) (hu : u.length=n) (hv : v.length=n) (hw : w.length=n) :
    (checker pw.length n π.length).M.run (encodeTuple [pw,u,v,w,π]) =
      PMF.pure (encodeTuple [pw,encodeTuple [v,u,w],π]) := by
  simpa [checker,checkExpr,eval] using route_run [pw.length,n,n,n,π.length] checkExpr [pw,u,v,w,π] (by simp [*])

noncomputable def machine (a n B : ℕ) : Machine 1 :=
  OutQ.outQuery (ThresholdOracleClock.machine (prepare a n).M) B

theorem submit {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (k : ZMod q) (gen : Word → Word → StateT σ PMF Word) (s : σ) (n B : ℕ)
    (lens : ∀ x, (code x).length=n) (cap : ∀ x t, ∀ r ∈ (proofPort (cipherRelation desc exp code g) gen x t).support,
      r.1.length≤B) :
    let O := fun z : Fin 1 × Word => proofPort (cipherRelation desc exp code g) gen z.2
    (machine (exp k).length n B).runWith O (encodeTuple [exp k,code (power g k),code v,code (power v k)]) s =
      gen (exp k) (statementWord code v (power g k) (power v k)) s := by
  intro O
  rw [machine,OutQ.runWith_outQuery _ _ O _ _ (ThresholdOracleClock.halts _ _ _ _) cap,
    ThresholdOracleClock.law,LamportR.runWith_closed,proof_packet _ _ _ _ n (lens _) (lens _) (lens _),
    PMF.pure_map,PMF.pure_bind]
  exact congrFun (swapped_valid desc exp code g v k gen) s

theorem cost (a n B : ℕ) : (machine a n B).cost ≤ (B+29)*(2*((prepare a n).bound+2)^2*(prepare a n).bound) :=
  (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ ((ThresholdOracleClock.cost _).trans (by
    have hc := Stage.cost (prepare a n)
    have ht : (prepare a n).M.time ≤ (prepare a n).bound := (Nat.le_add_right _ _).trans hc
    gcongr)))
end Foundations.ThresholdGSShareWireTape
