import Definitions.Def_Foundations_FSSigningBank

/-! # Uniform cost of sampling the full Fiat–Shamir signature bank in the ROM
The bound accounts for challenge bits, the supplied simulator description and
clock, every call of the repeated-session sampler and the ordered output packet.
Both constants are fixed before the machine, word bounds and bank depth. -/
namespace Foundations.FSSigningBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP FSSimPacket FSSigningBank MerkleBounds
theorem headCost (n ℓ : ℕ) : (headM n ℓ).cost≤KM*(10000*(n+ℓ+1))^2 := by
  apply (cost_parseCM_le _ _ (FSSimPacket.shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_frmL,room];omega
structure Args where
  sim : Machine
  width : ℕ
  bits : ℕ
  depth : ℕ
def size (a : Args) := a.sim.cost+a.width+a.bits+a.depth
private theorem price : Poly size (fun a => (bankM (sampler a.sim a.width a.bits) a.width a.depth).cost) := by
  let P := Poly size
  have m : P (fun a => a.sim.cost) := linear (fun a => by unfold size;omega)
  have n : P Args.width := linear (fun a => by unfold size;omega)
  have l : P Args.bits := linear (fun a => by unfold size;omega)
  have t : P Args.depth := linear (fun a => by unfold size;omega)
  have roomP := (const 32).mul (n.add (const 1))
  have head := ((const KM).mul (((const 10000).mul ((n.add l).add (const 1))).pow 2)).of_le (fun a => headCost a.width a.bits)
  have carry := ((((const 4).mul roomP).add (const 15921400)).mul m).of_le (fun a => Carry.cost_onFirst_le a.sim (room a.width))
  have sim : P (fun a => (sampler a.sim a.width a.bits).cost) := (((const 500000).mul head).mul carry).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
  have fit := (sim.of_le (fun a => (sampler a.sim a.width a.bits).time_le_cost)).add ((const 4).mul n)
  have capP := fit.add (const 2)
  have len := (t.add (const 2)).mul (((const 2).mul capP).add (const 1))
  have id := ((const KM).mul ((len.add (const 2)).pow 2)).of_le (fun a => cost_idM_le ((a.depth+2)*(2*cap (sampler a.sim a.width a.bits) a.width+1)))
  obtain ⟨C,d,H⟩ := FSSigningBank.uniform
  exact ((const C).mul (((((capP.add t).add sim).add sim).add id).add (const 1) |>.pow d)).of_le
    (fun a => H _ _ _ _)
theorem uniform : ∃ C d : ℕ,∀ (M : Machine) (n ℓ t : ℕ),
    (bankM (sampler M n ℓ) n t).cost≤C*(M.cost+n+ℓ+t+1)^d := by
  obtain ⟨C,d,H⟩ := price
  exact ⟨C,d,fun M n ℓ t => H ⟨M,n,ℓ,t⟩⟩
end Foundations.FSSigningBudget
