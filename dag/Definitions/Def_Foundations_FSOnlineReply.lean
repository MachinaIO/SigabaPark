import Definitions.Def_Foundations_FSOnlineProbe
import Definitions.Def_Foundations_FSLocalHash

/-! # Interactive verifier service using concrete ROM lookup and installation tapes
A selected call first runs the bounded fresh-address probe. Only a positive
reply invokes the one-session verifier, then installs its challenge with the
native programming tape. Repeated and oversized requests use the local service. -/
namespace Foundations.FSOnlineReply
open Cslib SigabaNeo ROM FiatShamirROMSound FSHistorySound FSCacheTape FSSoundDispatch
variable (h : ROM.Params) (v : Word → PMF Word)
noncomputable def answer (N n : ℕ) (sel : Bool) (q : Port) (s : St) : PMF (Word × St) :=
  ((FSOnlineProbe.machine h.maxInput N n).run (encodeTuple [q.2,wire s.1.table])).bind fun flag =>
    if sel && decide (flag=[true]) then (v q.2).bind fun c =>
      ((given N n).run (encodeTuple [q.2,wire s.1.table,c])).map (fun w =>
        let r := FSNativeSession.unpack s.1 q w
        (r.1,r.2,some (q.2,r.1)))
    else (FSLocalHash.service h N q s.1).map (fun r => (r.1,r.2,s.2))

theorem law (N n : ℕ) (sel : Bool) (q : Port) (s : St) (good : FSLocalHash.Good h N s.1)
    (hq : q.2.length≤n) (ht : (wire s.1.table).length≤n)
    (hv : ∀ c ∈ (v q.2).support,c.length≤n) :
    answer h v N n sel q s=reply h v sel q s := by
  have eq : q=(0,q.2) := Prod.ext (Subsingleton.elim ..) rfl
  rw [answer,FSOnlineProbe.law h N n s.1 q.2 good.1 hq ht,PMF.pure_bind]
  rw [show fresh h (0,q.2) s.1=fresh h q s.1 from rfl]
  simp only [List.cons.injEq,reduceCtorEq,and_true,decide_eq_true_eq,Bool.decide_eq_true]
  unfold reply
  by_cases hit : (sel && fresh h q s.1)=true
  · have freshPoint : s.1.table.lookup q.2=none := by
      have f := (Bool.and_eq_true_iff.mp hit).2
      exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp f).2
    simp only [hit,ite_true,PMF.map]
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    rw [install_law N n _ _ _ freshPoint good.1 hq (hv c hc) ht,PMF.pure_bind]
    simp only [Function.comp_apply,FSLocalHash.unpack]
    rfl
  · simp [hit,FSLocalHash.law _ _ _ _ good]
end Foundations.FSOnlineReply
