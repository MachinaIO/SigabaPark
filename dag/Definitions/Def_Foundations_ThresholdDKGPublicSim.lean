import Definitions.Def_Foundations_ThresholdDKGSealed

/-! Theorem 22.12, Games 4 and 5. Once honest-recipient encryptions have
been replaced with encryptions of zero, the programmed dealer's public
proposal can be generated from ideal coefficient commitments and corrupt
shares. Its construction uses only group division and field subtraction.
The other selected dealers are represented by their sealed subtotal. -/
namespace Foundations.ThresholdDKGPublicSim
open Cslib.Probability.PMF ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N : ℕ} [Fact q.Prime] {G PK Coins Ct S : Type} [CommGroup G]
abbrev Vec (q k : ℕ) := Fin k → ZMod q

def publicProposal (pk : Fin N → PK) (enc : PK → ZMod q → Coins → Ct) (L : Finset (Fin N))
    (total previous : Fin k → G) (shares prior : L → ZMod q) (r : Fin N → Coins) : Proposal N k G Ct :=
  ⟨fun j => enc (pk j) (if h : j∈L then shares ⟨j,h⟩-prior ⟨j,h⟩ else 0) (r j),
   fun i => total i / previous i⟩

def masked (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q) (enc : PK → ZMod q → Coins → Ct)
    (L : Finset (Fin N)) (c : Vec q k) (r : Fin N → Coins) : Proposal N k G Ct :=
  ⟨fun j => enc (pk j) (if j∈L then share c (x j) else 0) (r j),commit g c⟩

theorem open_sum (g : G) (hg : g^q=1) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (L : Finset (Fin N)) (c prior : Vec q k) (r : Fin N → Coins) :
    publicProposal pk enc L (commit g (c+prior)) (commit g prior)
      (fun j => share (c+prior) (x j)) (fun j => share prior (x j)) r = masked g pk x enc L c r := by
  have add (a b : ZMod q) : power g (a+b) = power g a * power g b := by
    have hm (m : ℕ) : g^(m%q)=g^m := by
      conv_rhs => rw [← Nat.mod_add_div m q,pow_add,pow_mul,hg,one_pow,mul_one]
    simp [power,ZMod.val_add,hm,pow_add]
  unfold publicProposal masked
  congr 1
  · funext j
    by_cases h : j∈L <;> simp [h,share,add_mul,Finset.sum_add_distrib]
  · funext i
    simp [commit,add]

theorem ideal_view (g : G) (hg : g^q=1) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (L : Finset (Fin N)) (board : PMF S) (prior : S → Vec q k)
    (coins : S → PMF (Fin N → Coins)) :
    (board.bind fun s => (coins s).bind fun r => (uniformOfFintype (Vec q k)).map fun c =>
      let total := c+prior s
      (s,commit g total,(fun j : L => share total (x j)),masked g pk x enc L c r)) =
    (uniformOfFintype (Vec q k)).bind (fun total => board.bind fun s => (coins s).map fun r =>
      let C := commit g total
      let a := fun j : L => share total (x j)
      (s,C,a,publicProposal pk enc L C (commit g (prior s)) a (fun j => share (prior s) (x j)) r)) := by
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind board)
  funext s
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm (uniformOfFintype _) (coins s)]
  apply congrArg (PMF.bind (coins s))
  funext r
  have h := uniformOfFintype_map_equiv (Equiv.addRight (prior s))
  conv_rhs => rw [← h,PMF.bind_map]
  change _ = (uniformOfFintype (Vec q k)).bind (fun c => PMF.pure
    (s,commit g (c+prior s),(fun j : L => share (c+prior s) (x j)),publicProposal pk enc L
    (commit g (c+prior s)) (commit g (prior s)) (fun j => share (c+prior s) (x j)) (fun j => share (prior s) (x j)) r))
  simp_rw [open_sum g hg pk x enc L]
  rfl

end Foundations.ThresholdDKGPublicSim
