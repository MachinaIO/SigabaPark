import Definitions.Def_Foundations_ThresholdVESSSimCost

/-! Specialization of the modular simulator to the OR statements for every
encrypted binary digit and the aggregate Chaum–Pedersen link per recipient.
The public input lists the two bases for each commitment coordinate. -/
namespace Foundations.ThresholdVESSSimSchedule
open SigabaNeo Cslib ThresholdElGamalFull PrimeShamirWords ThresholdVESSBitPlan
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]

abbrev Bit (N d : ℕ) := Fin N × Fin d
abbrev Coin (N d : ℕ) := Sum (Bit N d × Fin 3) (Fin N)
abbrev Branch (N d : ℕ) := Sum (Bit N d × Bool) (Fin N)
abbrev Slot (N d : ℕ) := Sum (Coin N d) (Branch N d)
abbrev Coord (N d : ℕ) := Branch N d × Bool
abbrev count (A : Type) [Fintype A] := Fintype.card A
noncomputable def idx (A : Type) [Fintype A] := Fintype.equivFin A

def unitRow {n : ℕ} (i : Fin n) (a : ZMod q) := fun j => if j=i then a else 0
def response : Branch N d → Coin N d
  | .inl (ij,false) => .inl (ij,1)
  | .inl (ij,true) => .inl (ij,2)
  | .inr i => .inr i
noncomputable def form : Slot N d → Form q (count (Coin N d))
  | .inl a => (0,unitRow (idx _ a) 1)
  | .inr (.inl (ij,false)) => (0,unitRow (idx (Coin N d) (.inl (ij,0))) (-1))
  | .inr (.inl (ij,true)) => (-1,unitRow (idx (Coin N d) (.inl (ij,0))) 1)
  | .inr (.inr _) => (-1,fun _ => 0)
noncomputable def formAt (i : Fin (count (Slot N d))) := form (q:=q) ((idx _).symm i)
noncomputable def posAt (i : Fin (count (Coord N d))) : Fin (count (Slot N d)) :=
  idx _ (.inl (response ((idx _).symm i : Coord N d).1))
noncomputable def negAt (i : Fin (count (Coord N d))) : Fin (count (Slot N d)) :=
  idx _ (.inr ((idx _).symm i : Coord N d).1)
noncomputable def machine (q P N d w b t : ℕ) [Fact q.Prime] :=
  ThresholdVESSSimBatch.tape P w b t (formAt (q:=q) (N:=N) (d:=d)) posAt negAt

def challenge (c : ZMod q) (r : Coin N d → ZMod q) : Branch N d → ZMod q
  | .inl (ij,false) => r (.inl (ij,0))
  | .inl (ij,true) => c-r (.inl (ij,0))
  | .inr _ => c

theorem values (c : ZMod q) (r : Fin (count (Coin N d)) → ZMod q) (j : Slot N d) :
    PrimeShamirWords.eval (form j) c r=Sum.elim (fun a => r (idx _ a)) (fun z => -challenge c (r ∘ idx _) z) j := by
  rcases j with a|⟨⟨i,h⟩,b⟩|i
  · simp [form,PrimeShamirWords.eval,unitRow,ite_mul]
  · cases b <;> simp [form,PrimeShamirWords.eval,unitRow,challenge,ite_mul,Function.comp_def] <;> ring
  · simp [form,PrimeShamirWords.eval,challenge]

variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
def statement (g : G) (pk : Fin N → G) (x : Fin N → ZMod q) (B : Board G N k d) : Branch N d → ElGamalStatementSigma.Cipher G
  | .inl ((i,j),false) => bitStatement pk B i j
  | .inl ((i,j),true) => (ElGamalStatementSigma.choices g (bitStatement pk B i j)).2
  | .inr i => link pk x B i

def coord (a : G × G) (b : Bool) := if b then a.2 else a.1
def leftBase (g : G) (y : ElGamalStatementSigma.Cipher G) (b : Bool) := coord (g,y.1) b
def rightBase (y : ElGamalStatementSigma.Cipher G) (b : Bool) := coord y.2 b
def commitment (g : G) (y : ElGamalStatementSigma.Cipher G) (z e : ZMod q) := ElGamalBitCoins.simulated g y e z

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
theorem powers (g : Additive H) (y : ElGamalStatementSigma.Cipher (Additive H)) (z e : ZMod q) (b : Bool) :
    (coord (commitment g y z e) b).toMul.val =
      power (leftBase g y b).toMul.val z * power (rightBase y b).toMul.val (-e) := by
  have term (u v : Additive H) : (z • u - e • v).toMul.val=power u.toMul.val z*power v.toMul.val (-e) := by
    rw [sub_eq_add_neg,←neg_smul]
    change (z • u).toMul.val * ((-e) • v).toMul.val=_
    exact congrArg₂ (· * ·) (congrArg Subtype.val (ThresholdVESSBoardProof.scalar H z u.toMul))
      (congrArg Subtype.val (ThresholdVESSBoardProof.scalar H (-e) v.toMul))
  cases b <;> exact term _ _

theorem cost : ∃ K a : ℕ,∀ (q P N d w b t : ℕ) [Fact q.Prime],
    (machine q P N d w b t).cost≤K*(N*d+N+w+b+t+1)^a := by
  obtain ⟨K,a,h⟩ := ThresholdVESSSimCost.uniform
  refine ⟨K*20^a,a,?_⟩
  intro q P N d w b t _
  let i : ThresholdVESSSimCost.Inputs := ⟨q,P,_,_,_,w,b,t,formAt (q:=q) (N:=N) (d:=d),posAt,negAt⟩
  have sz : ThresholdVESSSimCost.size i+1≤20*(N*d+N+w+b+t+1) := by
    simp [i,ThresholdVESSSimCost.size,Coord,Slot,Coin,Branch,Bit,count];omega
  exact (h i).trans (by rw [Nat.mul_assoc,←Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz _))

end Foundations.ThresholdVESSSimSchedule
