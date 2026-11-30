import Definitions.Def_Foundations_ThresholdRSAThreeResidues

/-! Exercise 22.9(b,c). Both encryption oracles sample all residues in
the public modulus, including zero and nonunits. The simulator forwards
left/right challenges and samples the preimage itself on auxiliary requests. -/
namespace Foundations.ThresholdRSAThreeResidues
open Cslib Foundations.ThresholdRSAThree
variable {n : ℕ} [NeZero n] {Msg Ct : Type}

def Reply (n : ℕ) (Ct : Type) {Msg : Type} : Query Msg → Type
  | .inl _ => ZMod n × Ct
  | .inr _ => (ZMod n × Ct) × Shares n

abbrev AType (n : ℕ) (Msg Ct : Type) :=
  (ℤ × ℤ) → ProbOracleComp (Reply n Ct (Msg := Msg)) Bool

noncomputable def enc (e : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct) (x : ZMod n) (m : Msg) :=
  (fun z => (x^e,z)) <$> encryptBody x m

noncomputable def lr (e : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct) (b : Bool) (m : Msg × Msg) := do
  let x ← ProbComp.uniform (ZMod n)
  enc e encryptBody x (if b then m.2 else m.1)

noncomputable def realOracle (d : ℤ) (u v : ℤ) (e : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct) (b : Bool) :
    (x : Query Msg) → ProbComp (Reply n Ct x)
  | .inl x => lr e encryptBody b x
  | .inr m => do
    let x ← ProbComp.uniform (ZMod n)
    let ct ← enc e encryptBody x m
    pure (ct,fun j => respond ct.1 (keys d u v j))

noncomputable def subOracle (i : Fin 3) (k : ℤ × ℤ) (e : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct) :
    (x : Query Msg) → ProbOracleComp (fun _ : Msg × Msg => ZMod n × Ct) (Reply n Ct x)
  | .inl x => ProbOracleComp.query x
  | .inr m => ProbOracleComp.sample do
    let x ← ProbComp.uniform (ZMod n)
    let ct ← enc e encryptBody x m
    pure (ct,simulateAll i k ct.1 x)

noncomputable def reducedTest (i : Fin 3) (e : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) (k : ℤ × ℤ) := win
    ((ProbOracleComp.simulate (subOracle i k e encryptBody) (A k)).run (lr e encryptBody b))

noncomputable def realTest (i : Fin 3) (e d : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) (k : ℤ × ℤ) :=
  let r := unmask i d k
  win ((A k).run (realOracle d r.1 r.2 e encryptBody b))

theorem test_eq (i : Fin 3) (e d : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct)
    (h : ∀ x : ZMod n, (x^e)^d=x) (A : AType n Msg Ct) (b : Bool) :
    realTest i e d encryptBody A b = reducedTest i e encryptBody A b := by
  funext k
  unfold realTest reducedTest
  dsimp only
  rw [ProbOracleComp.run_simulate]
  congr 2
  funext z
  cases z with
  | inl z => exact (ProbOracleComp.run_query ..).symm
  | inr m =>
    change _ = (ProbOracleComp.sample _).run _
    rw [ProbOracleComp.run_sample]
    unfold realOracle
    dsimp only
    congr 1
    funext x
    dsimp only [enc]
    simp only [bind_map_left]
    congr 1
    funext y
    have he := simulate_all d (unmask i d k).1 (unmask i d k).2 (x^e) i
    rw [h,keys_unmask] at he
    simp [he]

noncomputable def realGame (i : Fin 3) (e d : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) := observe n d i (realTest i e d encryptBody A b)

/-- Ordinary left/right game, with two independent uniform positive interval masks. -/
noncomputable def reducedGame (i : Fin 3) (e : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct)
    (A : AType n Msg Ct) (b : Bool) := observe n 0 i (reducedTest i e encryptBody A b)

theorem bit_error (i : Fin 3) (e d : ℕ) (encryptBody : ZMod n → Msg → ProbComp Ct)
    (h : ∀ x : ZMod n, (x^e)^d=x) (A : AType n Msg Ct) (b : Bool) :
    |realGame i e d encryptBody A b - reducedGame i e encryptBody A b| ≤ (d:ℝ)/n^2 := by
  unfold realGame reducedGame
  rw [test_eq i e d encryptBody h]
  exact single_view_bound n d (NeZero.pos n) i _ (fun _ => win_bounds _) (shift_bound n d (NeZero.pos n))

end Foundations.ThresholdRSAThreeResidues
