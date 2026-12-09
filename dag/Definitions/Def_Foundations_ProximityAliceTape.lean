import Definitions.Def_Foundations_ProximityAffineTape

/-! Native encoding of Alice's field-valued trace. The final field is the decoded
comparison; zero denotes acceptance. Her public schedule and master key are retained
as in ProximityPartyViews.aliceView. -/
namespace Foundations.ProximityAliceTape
open Cslib SigabaNeo SigabaNeo.Lattices.Algo PrimeShamirWords ProximityAffineTape ProximityComparison

def rows {P t : ℕ} (a b r : Fin t → ZMod P) : List (Form P (2*t)) :=
  (List.ofFn fun i : Fin t =>
    [(0,atCoord (left i) 1),(0,atCoord (right i) 1),(a i,atCoord (left i) 1),
     (r i*(a i-b i),atCoord (right i) (-1)),(r i*(a i-b i),fun _ => 0)]).flatten

def fields {P t : ℕ} [NeZero P] (w : ℕ) (a b r : Fin t → ZMod P) (m : Fin (2*t) → ZMod P) :=
  (List.ofFn fun i : Fin t =>
    let c : Coins P := (r i,m (left i),m (right i))
    [c.2.1,c.2.2,(server (a i) (b i) c).2.1,response (server (a i) (b i) c),decoded (a i) (b i) c]
    ).flatten.flatMap fun z => toBits w z.val

private theorem correct {P t : ℕ} [NeZero P] (w : ℕ) (a b r : Fin t → ZMod P)
    (m : Fin (2*t) → ZMod P) : output w (rows a b r) 1 m = fields w a b r m := by
  classical
  have coord (j : Fin (2*t)) (v : ZMod P) : (∑ i, atCoord j v i*m i) = v*m j := by
    simp [atCoord,ite_mul]
  simp only [output,rows,fields,List.flatMap_def,List.map_flatten,List.map_ofFn]
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext i
  simp [eval,coord,decoded_eq,server,response]
  ring_nf

theorem native {P t : ℕ} [Fact P.Prime] (Q : PRG.Params) (w h : ℕ) (a b r : Fin t → ZMod P)
    (hw : 2*P ≤ 2^w) (hQ : Q.outLen=h*(2*t)) (z : List Bool) (hz : z.length=Q.outLen) :
    let M := machine Q w h (2*t) (rows a b r)
    M.cost ≤ budget Q w h (2*t) (5*t) ∧ M.run (PRG.challengeWord Q z) =
      PMF.pure (fields w a b r (LinearSigma.unpack P h (2*t) z)) := by
  have size : (rows a b r).length = 5*t := by
    simp [rows,List.length_flatten,List.map_ofFn,Function.comp_def];ring
  exact ⟨size ▸ cost Q w h (2*t) _, (ProximityAffineTape.run Q w h (2*t) _ hw z hz hQ).trans
    (congrArg PMF.pure (correct ..))⟩

end Foundations.ProximityAliceTape
