import Definitions.Def_Foundations_ThresholdBLSTwistWire

/-! Count the actual G2 additions of the public roster computation, including doublings and the final sum. -/
namespace Foundations.ThresholdBLSGroupCost
open Pairing ThresholdBLSLinear ThresholdBLSEmbedding
variable {G : Type}

def scan (add : G → G → G) (base : G) : List Bool → G → G × ℕ
  | [],a => (a,0)
  | b::bs,a =>
    let dbl := add a a
    let next := if b then add dbl base else dbl
    let rest := scan add base bs next
    (rest.1,rest.2+if b then 2 else 1)

theorem scan_law (add : G → G → G) (base : G) (bs : List Bool) (a : G) :
    (scan add base bs a).1=bs.foldl (fun v b => let d := add v v; if b then add d base else d) a ∧
    (scan add base bs a).2≤2*bs.length := by
  induction bs generalizing a with
  | nil => simp [scan]
  | cons b bs ih =>
    have h₀ := (ih (add a a)).2
    have h₁ := (ih (add (add a a) base)).2
    cases b <;> simp only [scan,List.foldl_cons,List.length_cons,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor
    all_goals first | exact (ih _).1 | omega

variable (P : Certified.Params)
def mul (c : F P) (base : TwistPoint) :=
  scan P.val.add2 base (DLog.bitsLE (c.val.log2+1) c.val).reverse none

theorem multiple (c : F P) (base : TwistPoint) :
    (mul P c base).1=P.val.smul2 c.val base ∧ (mul P c base).2≤2*(P.val.q.log2+1) := by
  obtain ⟨eqn,le⟩ := scan_law P.val.add2 base (DLog.bitsLE (c.val.log2+1) c.val).reverse none
  refine ⟨eqn,le.trans ?_⟩
  rw [List.length_reverse,DHM.bitsLE_eq_toBits,SigabaNeo.Lattices.Algo.length_toBits]
  have h : c.val.log2 ≤ P.val.q.log2 := by
    by_cases z : c.val=0
    · simp [z]
    · exact (Nat.le_log2 (NeZero.ne P.val.q)).2 ((Nat.log2_self_le z).trans (ZMod.val_lt c).le)
  omega

variable {I R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
def row (mat : I → ThresholdSpanSharing.Form (F P) R) (pk : W) (u r : R) (i : I) :=
  let a := mul P (slope P mat u i) (ThresholdBLSTwistWire.read P pk)
  let b := mul P (offset P mat r i) P.val.gen2
  (P.val.encTwist (P.val.add2 a.1 b.1),a.2+b.2+1)

theorem roster (mat : I → ThresholdSpanSharing.Form (F P) R) (pk : W) (u r : R) (rows : List I) :
    (rows.map (fun i => (row P mat pk u r i).1))=rows.map (ThresholdBLSTwistWire.commit P mat pk u r) ∧
    (rows.map (fun i => (row P mat pk u r i).2)).sum≤rows.length*(4*(P.val.q.log2+1)+1) := by
  constructor
  · apply List.map_congr_left
    intro i _
    simp only [row,(multiple P _ _).1,ThresholdBLSTwistWire.commit]
  · induction rows with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      have ha := (multiple P (slope P mat u i) (ThresholdBLSTwistWire.read P pk)).2
      have hb := (multiple P (offset P mat r i) P.val.gen2).2
      apply (Nat.add_le_add _ ih).trans (Nat.add_comm ..).le
      change (mul P _ _).2 + (mul P _ _).2 + 1 ≤ _
      omega

end Foundations.ThresholdBLSGroupCost
