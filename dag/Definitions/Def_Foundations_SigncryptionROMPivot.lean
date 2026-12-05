import Definitions.Def_Foundations_ROMSigncryption
import Definitions.Def_Foundations_PKE_OneCCAtoCCA

/-! # One adaptive challenge position in shared-ROM signcryption
Selection, chosen-identity traffic, decryption and hashing retain the actual
six-channel machine semantics. A counter distinguishes the pivot call from
the prefix and suffix. On a fixed pivot only that call may depend on its bit. -/
namespace Foundations.SigncryptionROMPivot
open SigabaNeo Cslib ROM Signcryption
abbrev Joint := GameState × ROM.State
abbrev Query := Fin 6 × Word

noncomputable def native (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward b : Bool) (q : Query) : StateT Joint PMF Word :=
  Fin.lastCases (liftGame (ROM.hash h true q.2))
    (fun j => ROMSigncryption.handler h p i true forward b (j,q.2)) q.1

noncomputable def counted (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward : Bool) (mode : ℕ → Bool) (q : Query) (s : ℕ × Joint) :=
  (native h p i forward (mode s.1) q s.2).map fun r => (r.1,s.1+1,r.2)

noncomputable def play (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward : Bool) (mode : ℕ → Bool) (A : Machine 6) :=
  (A.runWith (counted h p i forward mode) (Signcryption.paramsWord p) (0,{},empty)).map (Prod.map id Prod.snd)

def pivot (j : ℕ) (b : Bool) (k : ℕ) := decide (k<j) || (decide (k=j) && b)

theorem constant (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward b : Bool) (A : Machine 6) :
    play h p i forward (fun _ => b) A = ROMSigncryption.ccaExp h p i forward b A := by
  apply ProbOracleComp.runWith_map_state (counted h p i forward (fun _ => b)) (native h p i forward b) Prod.snd
  intro q s
  simp [counted,PMF.map_comp,Function.comp_def]
  exact PMF.map_id _

theorem top (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (forward : Bool) (A : Machine 6) :
    play h p i forward (fun k => decide (k<A.time)) A = ROMSigncryption.ccaExp h p i forward true A := by
  rw [← constant]
  apply congrArg (PMF.map _)
  have bound := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (Signcryption.paramsWord p)).1
  have hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time (Signcryption.paramsWord p)) A.time :=
    bound.of_le fun q => by rcases q with _ | _ <;> simp
  apply PKE.runWith_congr_budget _ _ Prod.fst A.time _ _ hb _ (by simp)
  · intro q s hs
    simp [counted,hs]
  · intro q s r hr
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact le_rfl

theorem switch (j : ℕ) : pivot j true = (fun k => decide (k<j+1)) := by
  funext k
  rcases lt_trichotomy k j with lt|eq|gt
  · simp [pivot,lt,Nat.lt_succ_of_lt lt]
  · simp [pivot,eq]
  · simp [pivot,show ¬k<j by omega,show k≠j by omega,show ¬k<j+1 by omega]

end Foundations.SigncryptionROMPivot
