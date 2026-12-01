import Definitions.Def_Foundations_MerkleOnlineNative
import Definitions.Def_Foundations_MerkleVisitLoopCost
/-! # One native Merkle allocation machine for an entire bounded session
The width is chosen before any path is supplied. It accounts for every
serialized cache row, including repeated visits, and the unused key pool.
All requests at the public depth reuse the same machine description. -/
namespace Foundations.MerkleSessionAllocation
open SigabaNeo SigabaNeo.Tape.Prog Turing MerkleSlotSimulation
open MerkleVisitLoopRun MerkleVisitTable Cascade.RedLookup
abbrev W := List Bool
def width (Q d h k : ℕ) :=
  Q*d*(4*h+16*k+30)+Q*d+(d+1)*(12*(h+d*(8*k+5)+k+1))+Q*d

theorem poolSize (pool : ℕ → W × W) (i d k : ℕ)
    (fit : ∀ j,(pool j).1.length≤k ∧ (pool j).2.length≤k) :
    (encodeTuple (keys pool i d)).length≤d*(8*k+5) := by
  induction d generalizing i with
  | zero=>simp [keys,encodeTuple_nil]
  | succ d ih=>
    have a:=fit i
    have b:=ih (i+1)
    simp [keys,encodeTuple_cons,encodeTuple_nil,Nat.succ_mul] at *;omega

theorem tableSize (pool : ℕ → W × W) (pk : W) (g i h k : ℕ) (vs : Visits W)
    (key : pk.length≤k) (fit : ∀ j,(pool j).1.length≤k ∧ (pool j).2.length≤k)
    (paths : ∀ v∈vs,(encodeTuple v).length≤h) :
    (tableWord (rows pool pk g i vs)).length≤vs.length*(4*h+16*k+30) := by
  induction vs generalizing i with
  | nil=>simp [rows,tableWord,encodeTuple_nil]
  | cons v vs ih=>
    have a:=paths v (by simp)
    have b:=ih (i+1) (fun u hu=>paths u (by simp [hu]))
    have c:=fit i
    by_cases eq : i=g <;>
      simp [rows,tableWord,payload,eq,GGM.encE,encodeTuple_cons,encodeTuple_nil,Nat.succ_mul] at * <;> omega

theorem clock (Q d h k : ℕ) (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) (p : List W)
    (guess : g≤Q*d) (past : seen.length≤Q*d) (depth : p.length=d) (path : (encodeTuple p).length≤h)
    (paths : ∀ v∈seen,(encodeTuple v).length≤h) (key : pk.length≤k)
    (fit : ∀ j,(pool j).1.length≤k ∧ (pool j).2.length≤k) :
    (machine (width Q d h k) g d).run (encodeTuple (MerkleVisitLoop.fields (physical pool pk g seen [] p [])))=
      PMF.pure (encodeTuple [unary (seen.length+d),encodeTuple [],tableWord (rows pool pk g 0
        (seen++IndexedSignatureTree.touched [] p))]) := by
  subst d
  have T:=(tableSize pool pk g 0 h k seen key fit paths).trans (Nat.mul_le_mul_right _ past)
  have P:=poolSize pool seen.length p.length k fit
  let s:=physical pool pk g seen [] p []
  have cap : MerkleVisitEnvelope.bound p.length s≤width Q p.length h k := by
    unfold MerkleVisitEnvelope.bound MerkleVisitEnvelope.rowCap width
    simp only [s,physical,encodeTuple_nil,List.length_nil,List.append_nil,Nat.zero_add]
    have small : 12*((encodeTuple p).length+(encodeTuple (keys pool seen.length p.length)).length+pk.length+1)
        ≤ 12*(h+p.length*(8*k+5)+k+1) := by omega
    have prod:=Nat.mul_le_mul_left (p.length+1) small
    omega
  have kl (j n : ℕ) : (keys pool j n).length=n := by
    induction n generalizing j with
    | zero=>rfl
    | succ n ih=>simp [keys,ih]
  apply assignment
  · unfold width;omega
  · apply MerkleVisitEnvelope.safe _ _ _ _ cap (by rfl)
    simp [s,physical,kl]

theorem cost : ∃ C : ℕ,0<C ∧ ∀ (Q d h k g : ℕ),
    Q*(machine (width Q d h k) g d).cost ≤ Q*(C*((width Q d h k+1)*(d+1))^4) := by
  obtain ⟨C,pos,all⟩:=MerkleVisitLoopCost.cost
  exact ⟨C,pos,fun Q d h k g=>Nat.mul_le_mul_left Q (all _ _ _)⟩
end Foundations.MerkleSessionAllocation
