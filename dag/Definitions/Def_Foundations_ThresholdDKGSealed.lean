import Definitions.Def_Foundations_ThresholdDKGAggregate

/-! Section 22.4. A simulator given the full ideal coefficient vector and a
sealed board programs one honest polynomial by subtracting the selected
dealers' sum. The joint distribution includes board state, honest ciphertexts,
commitments and the ideal aggregate. Encryption randomness can be correlated
across recipients and depend on the sealed board. -/
namespace Foundations.ThresholdDKGSealed
open Cslib Probability Cslib.Probability.PMF ThresholdDealerSharing
open scoped ENNReal
variable {q k N : ℕ} [Fact q.Prime] {G PK Coins Ct S : Type} [CommGroup G]
abbrev Coeff (q k : ℕ) := Fin k → ZMod q

noncomputable def view (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (s : S) (r : Fin N → Coins) (c total : Coeff q k) :=
  (s,propose g pk x enc c r,total)

theorem programmed (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (board : PMF S) (subtotal : S → Coeff q k)
    (coins : S → PMF (Fin N → Coins)) :
    (board.bind fun s => (coins s).bind fun r => (uniformOfFintype (Coeff q k)).map
      (fun c => view g pk x enc s r c (c+subtotal s))) =
    (uniformOfFintype (Coeff q k)).bind (fun total => board.bind fun s =>
      (coins s).map (fun r => view g pk x enc s r (total-subtotal s) total)) := by
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind board)
  funext s
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm (uniformOfFintype _) (coins s)]
  apply congrArg (PMF.bind (coins s))
  funext r
  have h := uniformOfFintype_map_equiv (Equiv.addRight (subtotal s))
  conv_rhs => rw [← h,PMF.bind_map]
  simp [Function.comp_def]

/-- The real honest dealer uses bounded scalar coins and proves the relation
with its witness. The ideal simulator knows the aggregate, opens the honest
proposal consistently, and simulates its proof from the public statement. -/
theorem transcript (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q)
    (enc : PK → ZMod q → Coins → Ct) (board : PMF S) (subtotal : S → Coeff q k)
    (coins : S → PMF (Fin N → Coins)) (b : ℕ) {Proof : Type}
    (prove : S → (Fin N → Coins) → Coeff q k → PMF Proof)
    (sim : S → Proposal N k G Ct → PMF Proof) (ε : ℝ≥0∞)
    (zk : ∀ s r c, CloseTo (prove s r c) (sim s (propose g pk x enc c r)) ε) :
    let V := view g pk x enc
    CloseTo (board.bind fun s => (coins s).bind fun r => (LinearSigma.draws q b k).bind fun c =>
      (prove s r c).map fun π => (V s r c (c+subtotal s),π))
      ((uniformOfFintype (Coeff q k)).bind fun total => board.bind fun s => (coins s).bind fun r =>
        let c := total-subtotal s
        (sim s (propose g pk x enc c r)).map fun π => (V s r c total,π))
      (((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) + ε) := by
  intro V
  let addProof := fun v : S × Proposal N k G Ct × Coeff q k =>
    (sim v.1 v.2.1).map (fun π => (v,π))
  have eq := congrArg (fun μ => PMF.bind μ addProof) (programmed g pk x enc board subtotal coins)
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def] at eq
  change CloseTo _ ((uniformOfFintype (Coeff q k)).bind fun total => board.bind fun s =>
    (coins s).bind fun r => addProof (view g pk x enc s r (total-subtotal s) total)) _
  rw [← eq]
  apply CloseTo.bind_right board
  intro s _
  apply CloseTo.bind_right (coins s)
  intro r _
  exact (ThresholdReductionSetupTape.draws_close (q:=q) b k).bind
    (fun c _ => (zk s r c).map (fun π => (V s r c (c+subtotal s),π)))

end Foundations.ThresholdDKGSealed
