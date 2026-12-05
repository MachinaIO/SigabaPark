import Definitions.Def_Foundations_FDHRuntimeInverter
import Definitions.Def_Foundations_SigncryptionAEPortCost

/-! # Uniform cost of dynamic TDF initialization, adaptive ports and extraction
All three program descriptions, public-input and store bounds, and the
initializer are charged before the attacker or generated key is chosen. -/
namespace Foundations.FDHRuntimeCost
open SigabaNeo SigabaNeo.Inline Cslib ROM MerkleBounds FDHRuntimeDriver
open GGMRoutine CSM NonceRouteWorkspace
structure Args where
  A : Machine 2
  M : Ports
  init : Machine
  U : ℕ
  S : ℕ
  L : ℕ
def width (x : Args) := x.A.cost+x.init.cost+x.U+x.S+x.L+∑ j,(x.M j).cost
abbrev P := Poly width
local macro "polys" : tactic => `(tactic| repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def driver (x : Args) := QFetchU.machine [] x.U x.A
noncomputable def budget (x : Args) := core x.M x.A x.U x.S x.L
private theorem a : P (fun x => x.A.cost) := linear (by intro x;dsimp [width];omega)

private theorem u : P Args.U := linear (by intro x;dsimp [width];omega)

private theorem s : P Args.S := linear (by intro x;dsimp [width];omega)

private theorem l : P Args.L := linear (by intro x;dsimp [width];omega)

private theorem sum : P (fun x => ∑ j,(x.M j).cost) := linear (by intro x;dsimp [width];omega)

private theorem mc (j : Fin 3) : P (fun x => (x.M j).cost) := sum.of_le (fun x => Finset.single_le_sum (fun i _ => Nat.zero_le ((x.M i).cost)) (Finset.mem_univ j))

private theorem df : P (fun x => QFetchU.factor 2 0 x.U) := by
  have h_u := u
  unfold QFetchU.factor;polys

private theorem dc : P (fun x => (driver x).cost) := (df.mul a).of_le (fun x => QFetchU.machine_cost [] x.U x.A)

private theorem t : P (fun x => (driver x).time) := dc.of_le (fun x => (show (driver x).time≤(driver x).cost by unfold Machine.cost;omega))

private theorem power : P (fun x => 3^(tapes x.M)) := (sum.add (const 1)).of_le (by
  intro x
  have maxBound (v : Finset (Fin 3)) : 3^(v.sup (fun j => (x.M j).tapes))≤(∑ j,(x.M j).cost)+1 := by
    induction v using Finset.induction_on with
    | empty => simp
    | insert j v hj ih =>
      rw [Finset.sup_insert]
      rcases max_choice (x.M j).tapes (v.sup (fun j => (x.M j).tapes)) with g|g <;> rw [show _ ⊔ _=_ from g]
      · apply (GGMRoutine.pow_tapes_le' _).trans
        exact (Finset.single_le_sum (fun i _ => Nat.zero_le ((x.M i).cost)) (Finset.mem_univ j)).trans (Nat.le_succ _)
      · exact ih
  exact maxBound _)

private theorem bank : P (fun x => tapes x.M) := power.of_le (fun x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2≤3) (tapes x.M)))

private theorem padded (j : Fin 3) : P (fun x => (pad x.M j).cost) := by
  have h_power := power
  have h_bank := bank
  have ht := (mc j).of_le (fun x => (x.M j).time_le_cost)
  have hs : P (fun x => (x.M j).states) := (mc j).of_le (by
    intro x
    have b : (x.M j).states≤(x.M j).descLen := by
      unfold Machine.descLen Machine.entryBits
      have := Nat.one_le_pow (x.M j).tapes 3 (by norm_num)
      nlinarith [Nat.zero_le (6*(x.M j).states*3^(x.M j).tapes*3^0)]
    exact b.trans (Nat.le_add_left ..))
  have hz := hs.of_le (fun x => MLoop.size_le_self (x.M j).states)
  change P (fun x => (x.M j).time+6*(x.M j).states*3^(tapes x.M)*3^0*(4+4*tapes x.M+4*0+Nat.size 0+Nat.size (x.M j).states))
  polys

private theorem xx (j : Fin 3) : P (fun x => XX (driver x).time x.S (pad x.M j)) := by
  have h_t := t
  have h_s := s
  have m := padded j
  unfold XX;polys

private theorem times (j : Fin 3) : P (fun x => tT (driver x).time x.S (pad x.M j)) := ((const 5703).mul ((xx j).pow 2)).of_le (fun x => tT_le (driver x).time x.S (pad x.M j))

private theorem states (j : Fin 3) : P (fun x => (H x.M (driver x).time x.S j).states) :=
  ((const 3692).mul ((xx j).pow 2)).of_le (fun x => states_routM_le (driver x).time x.S (pad x.M j) 0)

private theorem clk : P (fun x => clock x.M (driver x).time x.S) := by
  simpa [clock,Fin.sum_univ_succ] using ((times 0).add ((times 1).add (times 2)))

private noncomputable def e := fun x : Args => 8+(42+(tapes x.M+tapes x.M+1+2))

private noncomputable def z := fun x : Args => 1+∑ j,(9+(H x.M (driver x).time x.S j).states)

private theorem he : P e := by
  have h_bank := bank
  unfold e;polys

private theorem ePow : P (fun x => 3^e x) := ((const (3^53)).mul (power.pow 2)).of_le (by
  intro x;rw [show e x=53+tapes x.M*2 by dsimp [e];omega,pow_add,pow_mul])

private theorem zP : P z := by
  have h0 := states 0;have h1 := states 1;have h2 := states 2
  unfold z
  simp only [Fin.sum_univ_three]
  polys

private theorem zSize : P (fun x => Nat.size (z x)) := zP.of_le (fun x => MLoop.size_le_self (z x))

private theorem desc : P (fun x => linDescFactor (H x.M (driver x).time x.S)) := by
  have h_ePow := ePow
  have h_zP := zP
  have h_he := he
  have h_zSize := zSize
  change P (fun x => 360*3^e x*(z x+4)*(4*e x+14+Nat.size (z x)));polys

private theorem factorCost : P (fun x => initFactorP (H x.M (driver x).time x.S)
    (clock x.M (driver x).time x.S) 0 x.L 0 x.S*(driver x).cost) := by
  have dh := desc
  have ch := clk
  have dc' := dc
  have lh := l
  have sh := s
  unfold initFactorP initFactor
  polys

theorem coreCost : P (fun x => (budget x).cost) :=
  factorCost.of_le (fun x => FDHRuntimeDriver.cost x.M x.A x.U x.S x.L)

theorem uniform : ∃ K d : ℕ,∀ x : Args,
    (FDHRuntimeInverter.machine x.init x.M x.A x.U x.S x.L).cost≤K*(width x+1)^d := by
  change P _
  have i : P (fun x => x.init.cost) := linear (by intro x;dsimp [width];omega)
  have a : P (fun x => x.A.cost) := linear (by intro x;dsimp [width];omega)
  have t := a.of_le (fun x => (show x.A.time≤x.A.cost by unfold Machine.cost;omega))
  have d := coreCost
  have dt := d.of_le (fun x => (budget x).time_le_cost)
  have ext : P (fun x => (GGMExt.extM (budget x).time).cost) := by
    change P (fun x => GGMExt.extClock (budget x).time+(GGMExt.extM (budget x).time).descLen)
    simp only [GGMExt.descLen_extM,GGMExt.extClock];polys
  obtain ⟨C,e,b⟩ := FDHRuntimeWires.uniform
  have dec := ((const C).mul ((t.add (const 1)).pow e)).of_le (fun x => b x.A.time)
  exact (((const 500000).mul (((const 500000).mul (((const 500000).mul i).mul d)).mul ext)).mul dec).of_le
    (fun x => FDHRuntimeInverter.cost x.init x.M x.A x.U x.S x.L)
end Foundations.FDHRuntimeCost
