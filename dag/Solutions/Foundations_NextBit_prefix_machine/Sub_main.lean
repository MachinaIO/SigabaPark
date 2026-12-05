import Definitions.Def_Foundations_CipherFixedQuery
import Definitions.Def_Foundations_PRG

open Foundations SigabaNeo Cslib.Probability.PMF

theorem solution (p : PRG.Params) (im : Impl PRG.sig) (i : Fin p.outLen) (D : Machine) :
    let A := QFetchU.machine (unary i.val) i.val D
    let game := (uniformWord p.seedLen).bind fun s => (PRG.gen p im s).bind fun r =>
      (D.run (r.take i.val)).map fun w => (r,(w,some i.val))
    PRG.predExp p im A = game ∧ A.cost ≤ QFetchU.factor 0 i.val i.val * D.cost ∧
      (PRG.Unpredictable p im →
        IndistBits p.secBits (QFetchU.factor 0 i.val i.val * D.cost)
          (prob game (fun z => PRG.predWins z.1 z.2)) (1/2)) := by
  intro A game
  have he : PRG.predExp p im A = game := by
    unfold PRG.predExp
    congr 1
    funext s
    congr 1
    funext r
    have ho : PRG.predOracle p r (Fin.last 0, unary i.val) none =
        PMF.pure (r.take i.val, some i.val) := by simp [PRG.predOracle,unary,i.isLt]
    rw [show A = QFetchU.machine (unary i.val) i.val D from rfl,
      QFetchU.machine_law _ _ _ _ _ (by
        rw [ho]; intro v hv; simp only [PMF.support_pure,Set.mem_singleton_iff] at hv
        subst v; simp),ho,PMF.pure_bind,LamportR.runWith_closed,PMF.map_comp]
    rfl
  have hc : A.cost ≤ QFetchU.factor 0 i.val i.val * D.cost := by
    simpa [A,unary] using QFetchU.machine_cost (unary i.val) i.val D
  refine ⟨he,hc,fun h => ?_⟩
  have hA := h A
  unfold PRG.predWinProb at hA
  rw [he] at hA
  exact hA.trans (by exact_mod_cast hc)
