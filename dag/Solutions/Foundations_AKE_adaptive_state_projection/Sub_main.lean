import Definitions.Def_Foundations_AKEGameProjection

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment
open AKEGameProjection

theorem solution {S U : Type} (d : Driver S) (e : Driver U) (f : S → U) (pf : Partner)
    (K : PMF W) (m : Mode) (ideal : Bool) (A : Machine 7) (w : W) (s : S) (rs : List Record)
    (law : ∀ q : Fin 7 × W, q.2.length≤A.time → ∀ u, (d.step q u).map (fun r => (r.1,f r.2))=e.step q (f u))
    (visible : ∀ u, d.publicLog u=e.publicLog (f u) ∧
      d.exposure u=e.exposure (f u) ∧ d.clock u=e.clock (f u)) :
    (A.runWith (deliver d pf K m ideal) w (s,rs)).map (fun r => (r.1,records f r.2))=
      A.runWith (deliver e pf K m ideal) w (f s,rs) := by
  exact AKEGameProjection.whole d e f pf K m ideal A w s rs law visible
