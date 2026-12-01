import Definitions.Def_Foundations_ThresholdGSChaumPedersenLoss

/-! # Programming a vector of threshold GS shares
Every accepted ciphertext produces one corrected Chaum–Pedersen statement
per decryptor. All statements read and update the same simulated hash table.
A vector of n shares therefore pays n individual programming charges. -/
namespace Foundations.ThresholdGSProofVectorLoss
open SigabaNeo Cslib ROM DLog SigmaProtocol ChaumPedersen FiatShamirROMProgramming
open FiatShamirROMChaumPedersen ThresholdGSChaumPedersenLoss Probability
open scoped ENNReal

noncomputable def issue (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ) (sim : Bool)
    (b a : ZMod P.q) (s : ROM.State) :=
  let y : (rel P hv).Y := statement b a
  let label := (rel P hv).encY y
  if sim then simulated p (implementation P p t) y s label
  else real p (implementation P p t) ⟨capacity P,p.chalLen⟩ a y s label

noncomputable def batch {q : ℕ} (f : ZMod q → StateT ROM.State PMF Word) :
    List (ZMod q) → StateT ROM.State PMF (List Word)
  | [],s => PMF.pure ([],s)
  | a::as,s => (f a s).bind fun r => (batch f as r.2).map fun z => (r.1::z.1,z.2)

theorem grows (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (b a : ZMod P.q) (s : ROM.State) (z : Word × ROM.State)
    (h : z∈(issue P hv p t true b a s).support) : z.2.table.length=s.table.length+1 := by
  simp only [issue,ite_true,simulated,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
  obtain ⟨c,_,tz,_,rfl⟩ := h
  rfl

theorem vector (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t) (b : ZMod P.q)
    (xs : List (ZMod P.q)) (s : ROM.State) (Q : ℕ) (cap : s.table.length+xs.length≤Q) :
    CloseTo (batch (issue P hv p t false b) xs s) (batch (issue P hv p t true b) xs s)
      (xs.length*(Q*atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹)) := by
  induction xs generalizing s with
  | nil => simp [batch,CloseTo.refl]
  | cons a xs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    apply CloseTo.bind
    · apply (one P hv p t hc ht b a s).mono
      gcongr
      exact_mod_cast (by simp at cap;omega : s.table.length≤Q)
    · intro r hr
      have h := grows P hv p t b a s r hr
      exact (ih r.2 (by simp at cap;omega)).map _

end Foundations.ThresholdGSProofVectorLoss
