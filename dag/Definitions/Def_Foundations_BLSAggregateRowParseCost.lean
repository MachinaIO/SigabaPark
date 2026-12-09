import Definitions.Def_Foundations_BLSAggregateRowParse
namespace Foundations.BLSAggregateRowParseCost
open SigabaNeo ROM Pairing BLSRecognition MerkleBounds ShamirRoot Cascade.PacketChain
open BLSAggregateRowParse BLSRouteCost

structure Args where
  msg : Word → Prop
  subgroup : Word → Prop
  r : Recognizer msg
  k : Recognizer subgroup
  B : ℕ
def size (i : Args) := i.B+i.r.machine.cost+i.k.machine.cost
abbrev P := Poly size
noncomputable def check (i : Args) (b : ℕ) :=
  chain (keyGate b) fun c => BLSAdmission.stage i.k c
    (chain (msgGate c) fun d => BLSAdmission.stage i.r d (keep d))
noncomputable def stage (i : Args) (pop : Bool) (b : ℕ) :=
  if pop then chain (framed b) fun c => BLSAdmission.stage (BLSPairFormat.recognizer b) c (check i c)
  else chain (plain b) (check i)
theorem bounded (pop : Bool) : Controlled size (fun i b => stage i pop b) := by
  have msg : P (fun i => i.r.machine.cost) := linear (by intro i;unfold size;omega)
  have sub : P (fun i => i.k.machine.cost) := linear (by intro i;unfold size;omega)
  have hc : Controlled size check := chainP keyGate_bound
    (admission Args.k sub (chainP msgGate_bound (admission Args.r msg keep_bound)))
  cases pop
  · exact chainP plain_bound hc
  · intro b hb
    have hr : P (fun i => (BLSPairFormat.recognizer (b i)).machine.cost) :=
      ((const _).mul ((((const 30).mul hb).add (const 50)).pow 2)).of_le fun i => BLSPairFormat.cost _
    exact GQCost.sqStage (framed_bound b hb) (admission (fun i => BLSPairFormat.recognizer (b i)) hr hc _ (framed_bound b hb))

theorem uniform : ∃ C e : ℕ, ∀ {I : Type} (G : Certified.Params) (c : I ↪ Word)
    (K : Subgroup G) (R : Message c) (pop : Bool) (B : ℕ),
    (machine G c K R pop B).M.cost ≤ C*(B+R.machine.cost+K.machine.cost+1)^e := by
  have b : P Args.B := linear (by intro i;unfold size;omega)
  have each (pop : Bool) := (bounded pop _ b).of_le (fun i => (stage i pop i.B).cost)
  obtain ⟨C,e,h⟩ := (each true).add (each false)
  refine ⟨C,e,?_⟩
  intro I G c K R pop B
  let i : Args := ⟨_,_,R,K,B⟩
  cases pop
  · exact (Nat.le_add_left ..).trans (h i)
  · exact (Nat.le_add_right ..).trans (h i)
end Foundations.BLSAggregateRowParseCost
