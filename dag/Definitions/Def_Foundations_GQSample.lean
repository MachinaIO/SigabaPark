import Definitions.Def_Foundations_Impl_RSAHashUnitCost
import Definitions.Def_Foundations_Impl_RSAHashChallengeLaw
import Definitions.Def_Foundations_Merkle_ProgramBounds
import Definitions.Def_Foundations_PreimageSigmaProtocol

/-! # Finite-bit sampling of GQ prover and simulator coins
Boneh–Shoup, Theorem 19.13 and Examples 19.5–19.6. Sample a unit from a
binary RSA modulus with the bounded gcd-based rejection program. After eight
trials per precision bit the fallback contributes at most 2⁻ˢ to any event.
The clock and description depend polynomially on bit width and precision.
-/
set_option maxHeartbeats 2500000
namespace Foundations.GQSample
open SigabaNeo SigabaNeo.Lattices.Algo Cslib NumberKit RSAHashBridge RSATDF
open RSA
open scoped ENNReal

noncomputable def draw (W s : ℕ) := RSAHashUnitMachine.machine W (8*s)

noncomputable def unitAt (n : ℕ) [NeZero n] (a : ℕ) : (ZMod n)ˣ :=
  if h : a∈units n then (unitEquiv n).symm ⟨a,h⟩ else 1

noncomputable def coins (W s n : ℕ) [NeZero n] : PMF (ZMod n)ˣ :=
  (unitLoop W n (8*s)).map (unitAt n)

theorem encode_draw (W s n : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) :
    (draw W s).run (toBits W n) = (coins W s n).map (fun a => toBits W (encodeUnit n a)) := by
  rw [draw,RSAHashUnitMachine.run_machine _ _ _ hn hw,coins,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro a ha
  obtain ⟨o,ho,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
  have hv : o.getD 1 ∈ units n := by
    cases o with
    | none => simp [units,hn]
    | some a => exact MachineLemmas.mem_support_tryLoop_some _ _ _ ho
  have h := congrArg Subtype.val ((unitEquiv n).apply_symm_apply ⟨o.getD 1,hv⟩)
  simp only [Function.comp_apply,unitAt,dif_pos hv]
  congr 1
  exact h.symm

theorem sampling_error (p q W s : ℕ) [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (hd : p≠q) (hw : p*q<2^W) (tight : 2^W ≤ 2*(p*q)) :
    Dominated (coins W s (p*q)) (Probability.PMF.uniformOfFintype (ZMod (p*q))ˣ) 1 ((1/2:ℝ)^s) := by
  let n := p*q
  have hn : 1<n := by dsimp [n];nlinarith [hp.two_le,hq.two_le]
  have hcard : 2^W ≤ 8*(units n).card := by have := quarter hp hq hd; dsimp [n] at *;omega
  have hN : 0<2^W := by positivity
  have htry := tryLoop_dominated (uniformBelow (2^W)) (units n) (units_nonempty hn) ((2^W:ℕ):ℝ≥0∞)⁻¹
    (fun a ha => uniformBelow_apply_of_lt ((Finset.mem_range.mp (Finset.mem_filter.mp ha).1).trans hw))
    (8*s) (δ:=(7/8:ℝ)^(8*s)) (by
      apply pow_defect_le _ _ hN _ (by norm_num)
      have hc : ((2^W:ℕ):ℝ) ≤ 8*((units n).card:ℝ) := by exact_mod_cast hcard
      have hp' : (0:ℝ)<(2^W:ℕ) := by exact_mod_cast hN
      rw [sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ hp'];linarith)
  have hmap := dominated_map htry (fun o => o.getD 1)
  rw [PMF.map_comp] at hmap
  change Dominated (unitLoop W n (8*s)) ((Probability.PMF.uniformOfFinset (units n) _).map id) _ _ at hmap
  rw [PMF.map_id,←show uniformUnit n = _ from dif_pos hn] at hmap
  have hm := dominated_map hmap (unitAt n)
  rw [unitLaw n hn,PMF.map_comp,show unitAt n ∘ encodeUnit n=id from ?_,PMF.map_id] at hm
  · apply RSATDF.Dominated.mono hm
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · funext u
    have h := (unitEquiv n u).2
    exact (dif_pos h).trans ((unitEquiv n).symm_apply_apply u)

theorem cost_uniform : ∃ K d : ℕ, ∀ W s, 0<W →
    (draw W s).cost ≤ K*(W+s+1)^d := by
  let z := fun i : ℕ × ℕ => i.1+i.2
  have hw : MerkleBounds.Poly z Prod.fst := MerkleBounds.linear (by intro i;dsimp [z];omega)
  have hs : MerkleBounds.Poly z Prod.snd := MerkleBounds.linear (by intro i;dsimp [z];omega)
  have h : MerkleBounds.Poly z (fun i => RSAHashUnitMachine.budget i.1 (8*i.2)) := by
    unfold RSAHashUnitMachine.budget RSAHashUnitMachine.stateBound RSAHashUnitMachine.storeBound
      RSAHashUnitMachine.scanTime RSAHashUnitMachine.trialTime RSAHashUnitMachine.callTime
      RSAHashUnitMachine.charge RSAHashUnitMachine.invBudget
    dsimp only
    with_reducible repeat' first | exact hw | exact hs | apply MerkleBounds.const | apply MerkleBounds.Poly.add |
      apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
  obtain ⟨K,d,h⟩ := h
  exact ⟨K,d,fun W s pos => (RSAHashUnitMachine.cost W (8*s) pos).trans (h (W,s))⟩
end Foundations.GQSample
