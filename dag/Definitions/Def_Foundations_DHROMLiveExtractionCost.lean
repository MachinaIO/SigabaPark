import Definitions.Def_Foundations_DHROMLiveExtraction
import Definitions.Def_Foundations_DHROMDecisionCost

/-! # Uniform time and description costs for interactive ROM postprocessing
The cost charges the native client, its clock, the decoder, the two
local tape machines, the bounded log and all forwarded decision ports. -/
namespace Foundations.DHROMLiveExtractionCost
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM ROMKDF CacheEncoding
open DHROMLiveExtraction DHROMDecisionHash MerkleBounds
structure Args (k : ℕ) where
  h : ROM.Params
  P : Machine
  A : Machine (k+1)
def width {k : ℕ} (u : Args k) := u.h.maxInput+u.h.outLen+u.P.cost+u.A.cost

set_option maxHeartbeats 1600000 in
theorem cost (k : ℕ) : ∃ K d : ℕ,∀ u : Args k,(machine u.h u.P u.A).cost≤K*(width u+1)^d := by
  let W := @width k
  have c (i : ℕ) : Poly W (fun _ => i) := MerkleBounds.const i
  have m : Poly W (fun u => u.h.maxInput) := linear (by intro u;dsimp [W,width];omega)
  have l : Poly W (fun u => u.h.outLen) := linear (by intro u;dsimp [W,width];omega)
  have ac : Poly W (fun u => u.A.cost) := linear (by intro u;dsimp [W,width];omega)
  have pc : Poly W (fun u => u.P.cost) := linear (by intro u;dsimp [W,width];omega)
  have atime := ac.of_le (fun u => (show u.A.time≤u.A.cost by unfold Machine.cost;omega))
  have pt := pc.of_le (fun u => u.P.time_le_cost)
  have clock := (((c 2).mul ((atime.add (c 2)).pow 2)).mul ac).of_le (fun u => ThresholdOracleClock.cost u.A)
  have a : Poly W (fun u => (finish u.P u.A).cost) :=
    ((pt.add (c 29)).mul clock).of_le (fun u => OutQ.cost_outQuery_le ..)
  have t := a.of_le (fun u => (show (finish u.P u.A).time≤(finish u.P u.A).cost by unfold Machine.cost;omega))
  have eb := (((c 2).mul m).add ((c 2).mul l)).add (c 6)
  have cache := (c 2).mul (t.mul (((c 2).mul eb).add (c 1)))
  have log := (c 2).mul (t.mul (((c 2).mul t).add (c 1)))
  have s : Poly W (fun u => space u.h (finish u.P u.A).time) := (((cache.add log).add ((c 2).mul t)).add (c 3))
  have b : Poly W (fun u => room u.h (finish u.P u.A).time (finish u.P u.A).time) :=
    (c 100).mul (((((s.add t).add m).add l).add t).add (c 2))
  have raw : Poly W (fun u => (HashHandler.machine u.h (finish u.P u.A).time (finish u.P u.A).time).cost) := by
    have parse := b.add ((c 2).mul (((c 8).mul b).add (c 2)))
    have work := ((parse.add ((c 3).mul l)).add ((c 300).mul (b.add (c 1)))).add m
    have rs := t.mul (((c 32).mul eb).add (c 25))
    exact ((c GGMHM.KM).mul (((work.add rs).add (c 83)).pow 2)).of_le
      (fun u => HashHandler.cost u.h (finish u.P u.A).time (finish u.P u.A).time)
  have sw : Poly W (fun u => swapWidth u.h (finish u.P u.A).time) := (((c 2).mul s).add ((c 2).mul t)).add (c 3)
  have swap : Poly W (fun u => (LamportGenU.swapM (swapWidth u.h (finish u.P u.A).time)).cost) := by
    have triple := ((c 2).mul (((c 5).mul sw).add (c 2))).add (c 1)
    have pair := sw.add ((c 2).mul (((c 8).mul sw).add (c 2)))
    exact ((c GGMHM.KM).mul (((pair.add triple).add (c 2)).pow 2)).of_le
      (fun u => LamportGenU.swap_cost _)
  have localCost : Poly W (fun u => (DHROMDecisionHash.localM u.h (finish u.P u.A).time).cost) :=
    (((c 500000).mul swap).mul raw).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  have lg := t.mul (((c 2).mul t).add (c 1))
  have rb : Poly W (fun u => (ReadHandler.machine u.h (finish u.P u.A).time (finish u.P u.A).time (finish u.P u.A).time).cost) := by
    have part := b.add ((c 2).mul (((c 8).mul b).add (c 2)))
    have body := (part.add ((c 3).mul (((c 8).mul b).add (c 2)))).add ((c 2).mul lg)
    exact ((c GGMHM.KM).mul (((body.add ((c 2).mul (((c 5).mul b).add (c 2)))).add (c 7)).pow 2)).of_le
      (fun u => ReadHandler.cost ..)
  have frame := ((c 2).mul (lg.add s)).add (c 2)
  have carry : Poly W (fun u => (Carry.onFirst u.P (DHROMTerminalReader.frameBound u.h (finish u.P u.A).time)).cost) :=
    ((((c 4).mul frame).add (c 15921400)).mul pc).of_le (fun _ => Carry.cost_onFirst_le ..)
  have first := (((c 500000).mul swap).mul rb).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  have rd : Poly W (fun u => (DHROMTerminalReader.reader u.h (finish u.P u.A).time u.P).cost) :=
    (((c 500000).mul first).mul carry).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  let arg (u : Args k) : SigncryptionAEPortCost.Args ((k+1)+1) k :=
    ⟨DHROMInteractiveReader.route,DHROMInteractiveReader.localM u.h (finish u.P u.A).time u.P,
      space u.h (finish u.P u.A).time,DHROMInteractiveReader.cap u.h u.P,finish u.P u.A,[],
      enc (finish u.P u.A).time empty⟩
  have init := s.of_le (fun u => size u.h _ _ empty (BoundedHost.initial ..))
  have sum : Poly W (fun u => ∑ j,((arg u).M j).cost) := by
    simp only [Fin.sum_univ_castSucc,arg,DHROMInteractiveReader.localM,Fin.lastCases_castSucc,
      Fin.lastCases_last,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact ((c (k+1)).mul localCost).add rd
  have charge : Poly W (fun u => SigncryptionAEPortCost.width (arg u)+1) :=
    (((((a.add s).add ((l.add pt).add (c 1))).add (c 0)).add init).add sum).add (c 1)
  obtain ⟨K,d,hh⟩ := SigncryptionAEPortCost.polynomial ((k+1)+1) k
  apply ((c K).mul (charge.pow d)).of_le
  intro u
  apply le_trans _ (hh (arg u))
  apply (DHROMDecisionAdversary.cost _ _ _ _ _ _).trans
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0<fixFactor ([]:Word).length))
end Foundations.DHROMLiveExtractionCost
