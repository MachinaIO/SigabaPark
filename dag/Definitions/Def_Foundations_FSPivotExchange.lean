import Definitions.Def_Foundations_FSHVZKPivotTape
import Definitions.Def_Foundations_FSPacketBudgets

/-! # Selected adaptive ROM HVZK exchange using both physical packet stages
The prepare stage emits the request and saved fields. The same resume machine
consumes the actual external challenger's answer in both worlds, including
invalid requests. The joint output retains the consumed bit as well as the
physical proof and programmed table. -/
namespace Foundations.FSPivotExchange
open Cslib SigabaNeo ROM Turing MultiTapeTM SigmaProtocol FSHVZKPackets FSCacheTape
variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
noncomputable def transaction (b : Bool) (n : ℕ) (w : Word) (s : ROM.State) :=
  ((FSHVZKPivotTape.head n).run (encodeTuple [wire s.table,w])).bind fun packet =>
    (chvzkOracle R p I b (0,unframe packet) false).bind fun a =>
      ((FSHVZKPivotTape.tail n).run (frame a.1++unframe (dropFrame packet))).map (fun out => (out,a.2))
theorem law (h : ROM.Params) (b : Bool) (n : ℕ) (w : Word) (s : ROM.State) (hw : w.length≤n) (ht : (wire s.table).length≤n)
    (ha : ∀ a ∈ (chvzkOracle R p I b (0,w) false).support,a.1.length≤n) :
    transaction R p I b n w s =
      ((stage R p I h true false (0,w) s).bind (exchange R p I b false)).map
        (fun a => (encodeTuple [a.1,wire a.2.1.table],a.2.2)) := by
  rw [←FSHVZKForward.law R p I h b w s,transaction,FSHVZKPivotTape.prepare _ _ _ hw ht,PMF.pure_bind]
  simp only [SigabaNeo.Tape.Prog.encodeTuple_cons,unframe_frame_append,dropFrame_frame_append]
  rw [FSHVZKForward.direct,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro a hmem
  rw [FSHVZKPivotTape.resume _ _ _ _ hw (ha _ hmem) ht,PMF.pure_map]
  rfl
end Foundations.FSPivotExchange
