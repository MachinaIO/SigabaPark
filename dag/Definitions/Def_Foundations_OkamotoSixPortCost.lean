import Definitions.Def_Foundations_BLSInline
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! The fixed six-port clock for five active channels and a private public-input fetch. -/
namespace Foundations.OkamotoSixPortCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape.Prog Cslib
open MRoutine GGMRoutine MerkleBounds BLSInline
structure Args where
  c : Config
  A : Machine c.ops
  few : c.ops≤6
  port : Fin c.ops

def size (x : Args) := x.A.cost+x.c.stateLen+x.c.replyLen+∑ j,(x.c.localM j).cost
abbrev P := Poly size
def base (x : Args) := size x+1
theorem baseP : P base := linear fun _ => le_rfl

theorem local_le (x : Args) (o : Fin x.c.ops) : (x.c.localM o).cost ≤ base x := by
  have h := Finset.single_le_sum (f:=fun j => (x.c.localM j).cost) (fun j _ => Nat.zero_le _) (Finset.mem_univ o)
  unfold base size;omega

theorem power (x : Args) : 3^(bank x.c) ≤ base x := by
  obtain ⟨j,_,hj⟩ := Finset.sup_mem_of_nonempty (f:=fun j => (x.c.localM j).tapes) (s:=Finset.univ)
    ⟨x.port,Finset.mem_univ _⟩
  change (x.c.localM j).tapes = bank x.c at hj
  rw [←hj]
  exact (pow_tapes_le' _).trans (local_le x j)

theorem bank_le (x : Args) : bank x.c ≤ base x :=
  (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2≤3) _)).trans (power x)

def padBound (b : ℕ) := b+6*b*b*(4+4*b+b)
theorem padded_le (x : Args) (o : Fin x.c.ops) : (padded x.c o).cost ≤ padBound (base x) := by
  let M := x.c.localM o
  have hc : M.cost ≤ base x := local_le x o
  have ht := M.time_le_cost.trans hc
  have hs : M.states ≤ base x := by
    apply le_trans _ hc
    apply le_trans (b:=M.descLen) _ (Nat.le_add_left ..)
    unfold Machine.descLen Machine.entryBits
    have := Nat.one_le_pow M.tapes 3 (by norm_num)
    nlinarith [Nat.zero_le (6*M.states*3^M.tapes*3^0)]
  have hz := (MLoop.size_le_self M.states).trans hs
  change M.time + 6*M.states*3^(bank x.c)*3^0*(4+4*bank x.c+4*0+Nat.size 0+Nat.size M.states) ≤ _
  simp only [pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero, Nat.size_zero]
  unfold padBound
  gcongr
  · exact power x
  · exact bank_le x

def width (b : ℕ) := b+b+padBound b+1
theorem width_le (x : Args) (o : Fin x.c.ops) :
    XX x.A.time x.c.stateLen (padded x.c o) ≤ width (base x) := by
  have h : x.A.time ≤ x.A.cost := Nat.le_add_right .. 
  have hv : x.A.time≤base x := by unfold base size;omega
  have hs : x.c.stateLen≤base x := by unfold base size;omega
  unfold XX width;gcongr; exact padded_le x o

theorem clock_le (x : Args) : clock x.c x.A.time ≤ 5703*(width (base x))^2 := by
  apply Finset.sup_le
  intro o _
  exact (tT_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le x o) _))

theorem uniform : ∃ K d : ℕ,∀ x : Args,(machine x.c x.A).cost≤K*(size x+1)^d := by
  let e := fun x : Args => 2*x.c.ops+2+(42+(bank x.c+bank x.c+1+2))
  let z := fun x : Args => 1+∑ o,(9+(handlers x.c x.A.time o).states)
  have hb := baseP
  have hk : P (fun x => bank x.c) := hb.of_le bank_le
  have ho : P (fun x => x.c.ops) := (const 6).of_le Args.few
  have he : P e := by unfold e; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have hp : P (fun x => 3^(e x)) := by
    apply ((const (3^59)).mul (hb.pow 2)).of_le
    intro x
    have le : e x ≤ 59+bank x.c*2 := by have := x.few;dsimp [e];omega
    exact (Nat.pow_le_pow_right (by decide : 0<3) le).trans (by rw [pow_add,pow_mul];gcongr;exact power x)
  have hw : P (fun x => width (base x)) := by
    unfold width padBound
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have hz : P z := by
    apply ((const 1).add (ho.mul ((const 9).add ((const 3692).mul (hw.pow 2))))).of_le
    intro x
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _o : Fin x.c.ops,(9+3692*(width (base x))^2) := by
        apply Finset.sum_le_sum;intro o _
        apply Nat.add_le_add_left
        exact (states_routM_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le x o) _))
      _ = _ := by simp
  have hs := hz.of_le (fun x => MLoop.size_le_self (z x))
  have hd : P (fun x => linDescFactor (handlers x.c x.A.time)) := by
    change P (fun x => 360*3^(e x)*(z x+4)*(4*e x+14+Nat.size (z x)))
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have hc := ((const 5703).mul (hw.pow 2)).of_le clock_le
  have hl : P (fun x => x.c.stateLen) := linear (by intro x;unfold size;omega)
  have hr : P (fun x => x.c.replyLen) := linear (by intro x;unfold size;omega)
  have ha : P (fun x => x.A.cost) := linear (by intro x;unfold size;omega)
  have hf : P (fun x => initFactorP (handlers x.c x.A.time) (clock x.c x.A.time) 0 x.c.replyLen 0 x.c.stateLen) := by
    unfold initFactorP initFactor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact (hf.mul ha).of_le (fun x => Machine.cost_inlineOracleInitP_le x.A _ [] _ _ 0 _)

end Foundations.OkamotoSixPortCost
