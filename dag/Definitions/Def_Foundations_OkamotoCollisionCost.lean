import Definitions.Def_Foundations_OkamotoCollisionTape
import Definitions.Def_Foundations_GQCost

/-! # Uniform binary-width cost of Okamoto collision processing -/
set_option maxRecDepth 8192
namespace Foundations.OkamotoCollisionCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open ShamirRoot RSAHashStages RSAHashWires GQTape SchnorrM SchnorrM.SchnorrImpl
open OkamotoCollisionTape LogFieldShift LogFieldCorrect RevocationTree.Call GQCost MerkleBounds
abbrev I := {P : ZP // P.Valid}
def size (i : I) := i.val.width
abbrev P := Poly size
theorem base : P (fun i => i.val.width) := linear fun _ => Nat.le_succ _
theorem sw : P (fun i => Sw i.val) := base.of_le fun i => Sw_le i.property
theorem header_bound : P (fun i => (header i.val (Sw i.val)).length) := by
  have b := (((((MerkleBounds.const 4).mul sw).add ((MerkleBounds.const 24).mul base)).add (MerkleBounds.const 19)).add
    (((MerkleBounds.const 2).mul sw).add ((MerkleBounds.const 2).mul base))).add (MerkleBounds.const 4)
  apply b.of_le
  intro i
  have e := Fpw_eq (P:=i.val) (par (Sw i.val))
  have e' : 2*(pw i.val (par (Sw i.val))).length+1=4*0+4*Sw i.val+24*i.val.width+19 := by simpa only [Fpw,length_frame,par] using e
  simp [header,encodeTuple_cons,encodeTuple_nil,length_sc,length_grp,size]
  omega

theorem correctP : P (fun i => (correct i.val i.property (Sw i.val)).bound) := by
  apply sqStage (z:=size)
  · change P (fun i => addCost (header i.val (Sw i.val)).length (correctCap i.val (Sw i.val)))
    simp only [addCost,correctCap]
    with_reducible repeat' first | exact header_bound | exact sw | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.mul | apply Poly.add
  · change P (fun i => singleCost (compBound i.val (Sw i.val)))
    simp only [singleCost,compBound,Nat.add_zero]
    with_reducible repeat' first | exact base | exact sw | exact MerkleBounds.const _ | apply Poly.pow | apply Poly.mul | apply Poly.add

theorem uniform : ∃ K d : ℕ, ∀ (P : ZP) (v : P.Valid), (solve P v).M.cost ≤ K*(P.width+1)^d := by
  have powP : P (fun i => (AccumulatorPower.machine (Sw i.val) (Sw i.val)).cost) :=
    ((MerkleBounds.const RSATDF.FSI.costF).mul (((sw.add sw).add (MerkleBounds.const 1)).pow 4)).of_le
      (fun i => AccumulatorPower.cost ..)
  have b : P (fun i => (solve i.val i.property).bound) := by
    unfold solve
    apply sqStage (sv _ _ _ ?_ ?_ correctP) (sqStage (sv _ _ _ ?_ ?_ correctP) (sqStage (rt _ _ ?_ ?_) powP))
    all_goals simp only [bytes,width,pairArg,productArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
    all_goals with_reducible repeat' first | exact sw | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,H⟩ := b
  exact ⟨K,d,fun P v => (Stage.cost _).trans (H ⟨P,v⟩)⟩
end Foundations.OkamotoCollisionCost
