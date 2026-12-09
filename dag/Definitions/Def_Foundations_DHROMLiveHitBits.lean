import Definitions.Def_Foundations_DHROMLiveHit

/-! # Uniform interactive-DH bit loss for an adaptive ROM hit
Both the client's tape clock and the extractor's full description length
are charged. The single query guess costs a multiplicative client clock. -/
namespace Foundations.DHROMLiveHitBits
open SigabaNeo Cslib ROM DLog ROMKDF DHSigncryptionROM MerkleBounds
open DHROMLiveHit
open DHROMAdaptiveIdentityHit (found)
structure Args (k : ℕ) where
  h : ROM.Params
  A : Machine (k+1)
  j : ℕ
  slot : ℕ
def width {k : ℕ} (u : Args k) := 1+u.h.maxInput+u.h.outLen+u.A.cost+u.j+u.slot

theorem cost (k : ℕ) : ∃ K d : ℕ,∀ u : Args k,(inverter u.h u.A u.j u.slot).cost≤K*(width u+1)^d := by
  let W := @width k
  have c (i : ℕ) : Poly W (fun _ => i) := MerkleBounds.const i
  have m : Poly W (fun u => u.h.maxInput) := linear (by intro u;dsimp [W,width];omega)
  have l : Poly W (fun u => u.h.outLen) := linear (by intro u;dsimp [W,width];omega)
  have a : Poly W (fun u => u.A.cost) := linear (by intro u;dsimp [W,width];omega)
  have j : Poly W (fun u => u.j) := linear (by intro u;dsimp [W,width];omega)
  have s : Poly W (fun u => u.slot) := linear (by intro u;dsimp [W,width];omega)
  have t : Poly W (fun u => u.A.time) := a.of_le (fun u => by unfold Machine.cost;omega)
  have cap : Poly W (fun u => LogPort.cap u.A.time) := t.mul (((c 2).mul t).add (c 1))
  have pick (idx : Args k → ℕ) (p : Poly W idx) : Poly W (fun u => (SlotTape.machine (LogPort.cap u.A.time) (idx u)).cost) :=
    ((c GGMHM.KM).mul (((cap.add ((p.add (c 1)).mul (((c 8).mul cap).add (c 14)))).add (c 1)).pow 2)).of_le
      (fun u => SlotTape.cost ..)
  have decoder : Poly W (fun u => (decode u.A.time u.j u.slot).cost) :=
    (((c 500000).mul (pick _ j)).mul (pick _ s)).of_le (fun u => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨K,d,law⟩ := DHROMLiveExtractionCost.cost k
  exact ((c K).mul (((((m.add l).add decoder).add a).add (c 1)).pow d)).of_le
    (fun u => law ⟨u.h,decode u.A.time u.j u.slot,u.A⟩)

theorem bits (k : ℕ) : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (bits slot : ℕ) (A : Machine (k+1)),
    (∀ B : Machine k, WinBits bits B.cost (prob (challenge G e B) (fun r => r.1=r.2))) →
    WinBits bits (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+slot)^d))
      (prob (rows h G e A) (found G slot)) := by
  obtain ⟨K,d,budget⟩ := cost k
  refine ⟨K,d,?_⟩
  intro h G e b slot A hard
  obtain ⟨j,hj,gap⟩ := loss h G e A slot
  have est := budget ⟨h,A,j,slot⟩
  have w : width (Args.mk h A j slot)+1≤2+h.maxInput+h.outLen+A.cost+A.time+slot := by dsimp [width];omega
  let U := inverter h A j slot
  have hardU := hard U
  have cap : U.cost≤K*(2+h.maxInput+h.outLen+A.cost+A.time+slot)^d := est.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _))
  unfold WinBits at *
  push_cast
  calc
    _ ≤ (2:ℝ)^b*(A.time*prob (challenge G e U) (fun r => r.1=r.2)) := mul_le_mul_of_nonneg_left gap (by positivity)
    _ = (A.time:ℝ)*((2:ℝ)^b*prob (challenge G e U) (fun r => r.1=r.2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hardU.trans (by exact_mod_cast cap)) (by positivity)
end Foundations.DHROMLiveHitBits
