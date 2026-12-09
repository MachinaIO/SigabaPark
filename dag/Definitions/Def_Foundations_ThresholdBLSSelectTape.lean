import Definitions.Def_Foundations_ThresholdBLSSource
import Definitions.Def_Foundations_GQExtractCost

/-! Execute the first-stage machine on its own public input while carrying the ordinary challenge key. -/
namespace Foundations.ThresholdBLSSelectTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires RSAHashStages ShamirRoot MerkleBounds
open ThresholdBLSSource
abbrev W := List Bool

def arg (input : W) := tuple [.literal input,.input]
def capacity (input : W) (L : ℕ) := bytes [input.length,L]
noncomputable def machine (A : Machine) (input : W) (L : ℕ) :=
  ShamirRoot.seq (routeN L [] (arg input)) (first (capacity input L) ⟨A,A.cost,le_rfl⟩)

theorem run (A : Machine) (input pk : W) (L : ℕ) (len : pk.length=L) :
    (machine A input L).M.run pk=(A.run input).map (fun raw => encodeTuple [raw,pk]) := by
  have init : (routeN L [] (arg input)).M.run pk=PMF.pure (encodeTuple [input,pk]) := by
    rw [routeN,routing _ _ _ _ len]
    simp [arg,eval_tuple,eval]
  have size : (MultiTapeTM.frame input ++ encodeTuple [pk]).length≤capacity input L := by
    simp [capacity,bytes,encodeTuple_cons,encodeTuple_nil,len]
    omega
  rw [machine,followed _ _ _ _ init]
  exact Carry.run_onFirst A _ input (encodeTuple [pk]) size

theorem source (A : Adversary) (cap : Limits) (input pk : W) :
    ((machine A.select input pk.length).M.run pk).map
      (fun raw => parse cap (CSM.peel raw).1) = start A cap input := by
  rw [run _ _ _ _ rfl,PMF.map_comp]
  unfold start
  congr 1
  funext raw
  simp [Function.comp_def,encodeTuple_cons,CSM.peel_frame]

set_option maxHeartbeats 800000 in
theorem uniform : ∃ C e : ℕ,∀ (A : Machine) (input : W) (L : ℕ),
    (machine A input L).M.cost≤C*(A.cost+input.length+L+1)^e := by
  let z := fun i : Machine × W × ℕ => i.1.cost+i.2.1.length+i.2.2
  have ha : Poly z (fun i => i.1.cost) := linear (by intro i;unfold z;omega)
  have hi : Poly z (fun i => i.2.1.length) := linear (by intro i;unfold z;omega)
  have hl : Poly z (fun i => i.2.2) := linear (by intro i;unfold z;omega)
  have hc : Poly z (fun i => capacity i.2.1 i.2.2) := by
    simp only [capacity,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero]
    exact ((MerkleBounds.const 2).mul (hi.add hl)).add (MerkleBounds.const 2)
  have hout : Poly z (fun i => 2*i.2.1.length+1+(2*i.2.2+1+0)) :=
    (((MerkleBounds.const 2).mul hi).add (MerkleBounds.const 1)).add
      ((((MerkleBounds.const 2).mul hl).add (MerkleBounds.const 1)).add (MerkleBounds.const 0))
  have hwire := GQCost.wire (f:=fun i : Machine × W × ℕ => i.2.2)
    (g:=fun i => 2*i.2.1.length+1+(2*i.2.2+1+0)) hl hout
  have hcarry := (((MerkleBounds.const 4).mul hc).add (MerkleBounds.const 15921400)).mul ha
  have h := ((MerkleBounds.const 500000).mul hwire).mul hcarry
  obtain ⟨C,e,hh⟩ := h
  refine ⟨C,e,fun A input L => (Stage.cost _).trans ?_⟩
  exact hh (A,input,L)

end Foundations.ThresholdBLSSelectTape
