import Definitions.Def_Foundations_FSBankFork

/-! # Uniform cost of the signing-bank and fork-controller tape in the ROM
The constants absorb serialization of the whole sampled signing bank, fresh
private coins, both challenge vectors and both copies of the guest program.
The cost of the supplied simulator and replay guest is explicit. -/
namespace Foundations.FSBankForkCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP FSBankFork MerkleBounds
structure Args where
  sim : Machine
  guest : Machine
  n : ℕ
  t : ℕ
  bits : ℕ
def size (a : Args) := a.sim.cost+a.guest.cost+a.n+a.t+a.bits
private theorem seedCost (n k : ℕ) : (seed n k).cost≤KM*(300*(n+k+1))^2 := by
  apply (cost_parseCM_le _ _ (lf_frmL ..) _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [pcount_frmL];omega
private theorem boxCost (n : ℕ) : (box n).cost≤KM*(20*(n+1))^2 := by
  apply (cost_pM_le _ (lf_frmL ..) _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;simp [pcount_frmL];omega
private theorem price : Poly size (fun a => (machine a.sim a.guest a.n a.t a.bits).cost) := by
  let P := Poly size
  have s : P (fun a => a.sim.cost) := linear (fun a => by unfold size;omega)
  have g : P (fun a => a.guest.cost) := linear (fun a => by unfold size;omega)
  have n : P Args.n := linear (fun a => by unfold size;omega)
  have t : P Args.t := linear (fun a => by unfold size;omega)
  have l : P Args.bits := linear (fun a => by unfold size;omega)
  have p := ((const 4).mul n).add (const 2)
  have init := ((const KM).mul (((const 300).mul ((p.add t).add (const 1))).pow 2)).of_le
    (fun a => seedCost (4*a.n+2) a.t)
  obtain ⟨C,d,F⟩ := FSSigningBudget.uniform
  let bank := fun a : Args => FSSigningBank.bankM (FSSimPacket.sampler a.sim a.n a.bits) a.n a.t
  have bankC : P (fun a => (bank a).cost) := ((const C).mul (((((s.add n).add l).add t).add (const 1)).pow d)).of_le
    (fun a => F _ _ _ _)
  have time := bankC.of_le (fun a => (bank a).time_le_cost)
  have front := ((const KM).mul (((const 20).mul (time.add (const 1))).pow 2)).of_le (fun a => boxCost (bank a).time)
  obtain ⟨K,D,H⟩ := FSPhysicalForkCost.uniform
  have fork := ((const K).mul (((((time.add (t.add (const 1))).add l).add g).add (const 1)).pow D)).of_le
    (fun a => H (bank a).time (a.t+1) a.bits a.guest)
  have seq (M N : Args → Machine) (hm : P (fun a => (M a).cost)) (hn : P (fun a => (N a).cost)) :
      P (fun a => ((M a).andThenLin (N a)).cost) := (((const 500000).mul hm).mul hn).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
  exact seq _ _ init (seq _ _ bankC (seq _ _ front fork))
theorem uniform : ∃ C d : ℕ,∀ (sim guest : Machine) (n t ℓ : ℕ),
    (machine sim guest n t ℓ).cost≤C*(sim.cost+guest.cost+n+t+ℓ+1)^d := by
  obtain ⟨C,d,H⟩ := price
  exact ⟨C,d,fun s g n t ℓ => H ⟨s,g,n,t,ℓ⟩⟩
end Foundations.FSBankForkCost
