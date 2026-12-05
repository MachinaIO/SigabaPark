import Definitions.Def_Foundations_MerkleIssuedTape
/-! # Online Merkle key selection at the first visit to a node
The visit tape grows chronologically, including duplicate visits. A scan
returns the first row, so later visits use the originally assigned key.
The planted row contains only the challenger public key. -/
namespace Foundations.MerkleVisitTable
open SigabaNeo Cascade.RedLookup GGM GGMHM MerkleSlotSimulation
abbrev W := List Bool
def payload (pool : ℕ → W × W) (pk : W) (g i : ℕ) : Bool × W :=
  if i=g then (true,pk) else (false,encodeTuple [(pool i).1,(pool i).2])
def rows (pool : ℕ → W × W) (pk : W) (g : ℕ) : ℕ → Visits W → VTable
  | _,[] => []
  | i,v::vs => (encodeTuple v,payload pool pk g i)::rows pool pk g (i+1) vs

theorem append (pool : ℕ → W × W) (pk : W) (g : ℕ) (vs ns : Visits W) (i : ℕ) :
    rows pool pk g i (vs++ns)=rows pool pk g i vs++rows pool pk g (i+vs.length) ns := by
  induction vs generalizing i with
  | nil => simp [rows]
  | cons v vs ih => simp [rows,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem first (pool : ℕ → W × W) (pk : W) (g : ℕ) (vs : Visits W) (v : List W) (i : ℕ) :
    lookV (rows pool pk g i vs) (encodeTuple v)=
      if v∈vs then some (payload pool pk g (i+vs.idxOf v)) else none := by
  induction vs generalizing i with
  | nil => simp [rows,lookV]
  | cons u vs ih =>
    by_cases e : u=v
    · subst u;simp [rows,lookV]
    · have diff : encodeTuple u≠encodeTuple v := fun h => e (encodeTuple_injective h)
      change (List.find? _ ((encodeTuple u,payload pool pk g i)::rows pool pk g (i+1) vs)).map _=_
      simp only [List.find?_cons,decide_eq_false diff]
      change lookV (rows pool pk g (i+1) vs) (encodeTuple v)=_
      rw [ih];by_cases mem : v∈vs <;> simp [e,Ne.symm e,mem,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem online (Be slots B g : ℕ) (pool : ℕ → W × W) (pk : W) (seen : Visits W) (path v : List W)
    (visit : v∈IndexedSignatureTree.touched [] path)
    (cap : (rows pool pk g 0 (seen++IndexedSignatureTree.touched [] path)).length≤slots)
    (entries : ∀ e∈rows pool pk g 0 (seen++IndexedSignatureTree.touched [] path),EntOK Be e)
    (fit : (encodeTuple [encodeTuple v,tableWord (rows pool pk g 0 (seen++IndexedSignatureTree.touched [] path))]).length≤B) :
    let next:=seen++IndexedSignatureTree.touched [] path
    (lookupM Be slots B).run (encodeTuple [encodeTuple v,tableWord (rows pool pk g 0 next)])=
      PMF.pure (resultWord (some (if next.idxOf v = g then (true,pk) else
        (false,encodeTuple [(pool (next.idxOf v)).1,(pool (next.idxOf v)).2])))) := by
  intro next
  rw [run_lookupM _ _ _ _ _ cap entries fit,first,if_pos (List.mem_append_right seen visit)]
  simp [payload,target,next]
end Foundations.MerkleVisitTable
