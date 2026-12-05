import Definitions.Def_Foundations_Yao_AuthRedTerminalCost

/-! Polynomial clock and description bounds for the terminal reduction. -/
namespace Foundations.Yao.AuthRedMachineCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter MerkleBounds
open AuthRedBounds AuthRedInstall

noncomputable def T (a : Args) := (AuthRedDriver.machine a.p a.κ a.A).time
noncomputable def ms (a : Args) := AuthRedMachine.localM a.p a.k a.κ a.ι a.j (T a) a.M
def width (a : Args) := AuthRedMachine.width a.κ a.M.time
def points (a : Args) := AuthRedMachine.points a.p a.ι
noncomputable def K (a : Args) := tapes (ms a)
noncomputable def padded (a : Args) (o : Fin 4) := reserve (ms a o) (K a) (fits (ms a) o)
noncomputable def H (a : Args) := handlers a.p a.κ (T a) (ms a) (width a) (points a)

theorem driver : P T := by
  have batime := hatime
  have blimit := hlimit
  have bA := hA

  apply Poly.of_le _ (fun a : Args => (show (AuthRedDriver.machine a.p a.κ a.A).time ≤ (AuthRedDriver.machine a.p a.κ a.A).cost by unfold Machine.cost;omega).trans (AuthRedDriver.cost ..));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem atDriver {f : Args → ℕ} (hf : P f) : P (fun a => f {a with T := T a}) := by
  obtain ⟨c,d,h⟩ := hf
  apply Poly.of_le _ (fun a : Args => h {a with T := T a})
  simp only [AuthRedOrdinaryCost.size,PrepCost.size]
  have bsec := hsec
  have binputs := hinputs
  have boutputs := houtputs
  have bgates := hgates
  have bk := hk
  have bκ := hκ
  have bι := hι
  have bA := hA
  have bM := hM
  have bt := driver
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem localCost (o : Fin 4) : P (fun a => (ms a o).cost) := by
  by_cases h0 : o=0
  · subst o;exact atDriver AuthRedOrdinaryCost.cost
  by_cases h3 : o=3
  · subst o;exact atDriver AuthRedTerminalCost.last
  have bt := driver
  have bE := hE
  have bp : P (fun a => (paramsWord a.p).length) := hlimit.of_le (fun a => Nat.le_add_left ..)
  have hl : P (fun a => (if o=1 then paramsWord a.p else []).length) := by by_cases h : o=1 <;> simp [h];exact bp;exact const 0
  simp only [ms,AuthRedMachine.localM,h0,h3,ite_false]
  apply Poly.of_le _ (fun a : Args => AuthRedChannels.cost_public (if o=1 then paramsWord a.p else []) (T a+AuthRedChannel.bound a.p a.κ));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem tapePower : P (fun a => 3^(K a)) := by
  have h (o : Fin 4) : P (fun a => 3^(ms a o).tapes) := (localCost o).of_le (fun a => GGMRoutine.pow_tapes_le' _)
  apply (maximum (maximum (h 0) (h 1)) (maximum (h 2) (h 3))).of_le
  intro a
  change 3^(tapes (ms a)) ≤ _
  have powmax (x y : ℕ) : 3^max x y = max (3^x) (3^y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_right (by decide : 0<3) h)]
    · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_right (by decide : 0<3) h)]
  simp only [AuthRedInstall.tapes,powmax]
  exact le_rfl

theorem paddedCost (o : Fin 4) : P (fun a => (padded a o).cost) := by
  have bA := localCost o
  have bt := time bA
  have bs : P (fun a => (ms a o).states) := bA.of_le (fun a => by
    let m := ms a o
    change m.states ≤ m.cost
    have hs : m.states ≤ m.descLen := by
      unfold Machine.descLen Machine.entryBits
      have : 1 ≤ 3 ^ m.tapes := Nat.one_le_pow _ _ (by norm_num)
      have : 1 ≤ 3 ^ (0 : ℕ) := le_refl _
      nlinarith [Nat.zero_le (6*m.states*3^m.tapes*3^0)]
    unfold Machine.cost;omega)
  have bz : P (fun a => Nat.size (ms a o).states) := bs.of_le (fun a => MLoop.size_le_self _)
  have bp := tapePower
  have bk : P K := bp.of_le (fun a => (Nat.le_of_lt (show K a < 2^(K a) from Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left (by decide : 2≤3) _))
  change P (fun a => (ms a o).time + 6*(ms a o).states*3^(K a)*3^0*
    (4+4*(K a)+4*0+Nat.size 0+Nat.size (ms a o).states))
  repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem widths (o : Fin 4) : P (fun a => width a o) := by
  have bκ := hκ
  have bt := hmt
  unfold width AuthRedMachine.width
  by_cases h : o=0 <;> by_cases l : o=3 <;> simp [h,l] <;> repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem lengths (o : Fin 4) : P (fun a => (points a o).length) := by
  have bg := hgates
  unfold points AuthRedMachine.points
  by_cases h : o=0 <;> by_cases l : o=3 <;> simp [h,l,HostBatch.points_length] <;> repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem resources (o : Fin 4) :
    P (fun a => (H a o).time) ∧ P (fun a => Fintype.card (H a o).State) := by
  have t := driver
  have e := hE
  have i := hι
  have w := widths o
  have l := lengths o
  have m := paddedCost o
  have z (a : Args) := AuthRedMachine.widths a.p a.ι o
  let extra := fun a : Args => AuthRedHandler.extra (points a o) (width a o) (AuthRedChannel.bound a.p a.κ)
  have ex : P extra := by unfold extra AuthRedHandler.extra;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have xx : P (fun a => GGMRoutine.XX (T a) (extra a) (padded a o)) := by unfold GGMRoutine.XX;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  constructor
  · have rt : P (fun a => GGMRoutine.tT (T a) (extra a) (padded a o)) := by
      apply Poly.of_le _ (fun a : Args => GGMRoutine.tT_le (T a) (extra a) (padded a o));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
    apply Poly.of_le _ (fun a : Args => AuthRedChannel.routine_time (padded a o) (T a)
      (AuthRedChannel.bound a.p a.κ) (a.ι+3) (width a o) (points a o) (z a))
    unfold HostBatch.timeStep MRoutine.queryTime;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  · have rs : P (fun a => (GGMRoutine.routM (T a) (extra a) (padded a o) 0).states) := by
      apply Poly.of_le _ (fun a : Args => GGMRoutine.states_routM_le (T a) (extra a) (padded a o) 0);repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
    apply Poly.of_le _ (fun a : Args => AuthRedChannel.routine_states (padded a o) (T a)
      (AuthRedChannel.bound a.p a.κ) (a.ι+3) (width a o) (points a o) (z a))
    unfold HostBatch.stateStep;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem total : P (fun a => (AuthRedMachine.machine a.p a.k a.κ a.ι a.j a.M a.A).cost) := by
  have bs : P (fun a => ∑ o, Fintype.card (H a o).State) := by
    simp only [Fin.sum_univ_four];exact ((((resources 0).2).add (resources 1).2).add (resources 2).2).add (resources 3).2
  have bc : P (fun a => clock (H a)) := maximum (maximum (resources 0).1 (resources 1).1)
    (maximum (resources 2).1 (resources 3).1)
  have bl := hlimit
  have cap : P (fun a => AuthRedInline.cap a.p a.κ) := by unfold AuthRedInline.cap;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have bpow := tapePower
  have bm : P (fun a => 3^(42+(K a+K a+1+2))) := by simp only [pow_add];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  let y := fun a : Args => (∑ o, Fintype.card (H a o).State)+clock (H a)+AuthRedInline.cap a.p a.κ+
    3^(42+(K a+K a+1+2))+1
  have by' : P y := by unfold y;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have factor (a : Args) := HashSignS.factor_gen (H a) (clock (H a)) (AuthRedInline.cap a.p a.κ) 1 1 (y a)
  have hf (a : Args) : InlineFwd.fwdFactor0 (H a) (clock (H a)) (AuthRedInline.cap a.p a.κ) 1 * InlineFwd.wsFactor 1 ≤
      HashSignS.factK 4 1 1*(y a)^20 := by
    have h : y a ≤ 1*(y a)^4 := by rw [Nat.one_mul];exact Nat.le_pow (by decide)
    apply factor a
    · exact Nat.succ_pos _
    · exact (Nat.le_add_right .. |>.trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..)).trans h
    · exact (Nat.le_add_left .. |>.trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..)).trans h
    · exact (Nat.le_add_left .. |>.trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..)).trans h
    · exact le_rfl
    · refine le_trans ?_ h
      change 3^(42+(K a+K a+1+2)) ≤ y a
      dsimp only [y];omega
  have btime := hatime
  have bA := hA
  apply Poly.of_le _ (fun a : Args => (AuthRedInline.cost a.p a.κ a.A (H a)
    (AuthRedChannel.encode a.p a.κ none) (clock (H a))).trans (Nat.mul_le_mul_right _ (hf a)));repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

end Foundations.Yao.AuthRedMachineCost
