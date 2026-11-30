import Definitions.Def_Foundations_PRFOutputBlocksOracle
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-! # Private comparison with a noncolluding server
Boneh–Shoup §4.8, Figure 4.17. In each field comparison, the shared masks
and Bob's multiplier are independent uniform field elements. The laws below
include the parties' local coins and the server's complete transcript. -/
namespace Foundations.ProximityComparison
open Cslib

abbrev Coins (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- Coins are ordered as the multiplier, the additive input mask, and the response mask. -/
def server {p : ℕ} (a b : ZMod p) (c : Coins p) : Coins p :=
  (c.1,a+c.2.1,c.1*(b+c.2.1)+c.2.2)

def response {p : ℕ} (v : Coins p) := v.1*v.2.1-v.2.2

def decoded {p : ℕ} (a b : ZMod p) (c : Coins p) := response (server a b c)+c.2.2

theorem decoded_eq {p : ℕ} (a b : ZMod p) (c : Coins p) : decoded a b c = c.1*(a-b) := by
  unfold decoded response server
  ring

def serverEquiv {p : ℕ} (a b : ZMod p) : Coins p ≃ Coins p where
  toFun := server a b
  invFun v := (v.1,v.2.1-a,v.2.2-v.1*(b+(v.2.1-a)))
  left_inv c := by rcases c with ⟨r,x,y⟩; simp [server]
  right_inv v := by rcases v with ⟨r,x,y⟩; simp [server]

/-- Alice keeps her two masks and receives the response. -/
def alice {p : ℕ} (a b : ZMod p) (c : Coins p) : Coins p :=
  (c.2.1,c.2.2,response (server a b c))

noncomputable def aliceEquiv {p : ℕ} [Fact p.Prime] (a b : ZMod p) (h : a ≠ b) : Coins p ≃ Coins p where
  toFun := alice a b
  invFun v := ((v.2.2+v.2.1)/(a-b),v.1,v.2.1)
  left_inv c := by
    rcases c with ⟨r,x,y⟩
    simp [alice,server,response]
    field_simp [sub_ne_zero.mpr h]
    ring
  right_inv v := by
    rcases v with ⟨x,y,z⟩
    simp [alice,server,response]
    field_simp [sub_ne_zero.mpr h]
    ring

noncomputable def U (p : ℕ) [Fact p.Prime] := Probability.PMF.uniformOfFintype (Coins p)

theorem server_private (p : ℕ) [Fact p.Prime] (a b : ZMod p) : (U p).map (server a b) = U p :=
  Probability.PMF.uniformOfFintype_map_equiv (serverEquiv a b)

theorem alice_private (p : ℕ) [Fact p.Prime] (a b : ZMod p) (h : a ≠ b) :
    (U p).map (alice a b) = U p := Probability.PMF.uniformOfFintype_map_equiv (aliceEquiv a b h)

theorem true_positive (p : ℕ) [Fact p.Prime] (a : ZMod p) : (U p).map (decoded a a) = PMF.pure 0 := by
  have he : decoded a a = Function.const _ 0 := by funext c;simp [decoded_eq]
  rw [he,PMF.map_const]

theorem decoded_uniform (p : ℕ) [Fact p.Prime] (a b : ZMod p) (h : a ≠ b) :
    (U p).map (decoded a b) = Probability.PMF.uniformOfFintype (ZMod p) := by
  let e : ZMod p ≃ ZMod p :=
    {toFun := (· * (a-b)),invFun := (· / (a-b)),
     left_inv := fun r => mul_div_cancel_right₀ r (sub_ne_zero.mpr h),
     right_inv := fun r => div_mul_cancel₀ r (sub_ne_zero.mpr h)}
  have hf : decoded a b = e ∘ Prod.fst := by funext c; exact decoded_eq .. 
  rw [hf,← PMF.map_comp]
  have hp : (U p).map Prod.fst = Probability.PMF.uniformOfFintype (ZMod p) :=
    Probability.PMF.uniformOfFintype_prod_map_fst
  rw [hp,Probability.PMF.uniformOfFintype_map_equiv]

theorem false_positive (p : ℕ) [Fact p.Prime] (a b : ZMod p) (h : a ≠ b) :
    (((U p).map (decoded a b)) 0).toReal = (p : ℝ)⁻¹ := by
  rw [decoded_uniform _ _ _ h]
  simp [Probability.PMF.uniformOfFintype,ZMod.card]

theorem fresh_server (p t : ℕ) [Fact p.Prime] (a b : Fin t → ZMod p) :
    (Probability.PMF.uniformOfFintype (Fin t → Coins p)).map
      (fun c i => server (a i) (b i) (c i)) =
    Probability.PMF.uniformOfFintype (Fin t → Coins p) :=
  Probability.PMF.uniformOfFintype_map_equiv (Equiv.piCongrRight fun i => serverEquiv (a i) (b i))

private theorem alice_response {p : ℕ} (a b : ZMod p) (c : Coins p) :
    alice a b c = (c.2.1,c.2.2,c.1*(a-b)-c.2.2) := by
  unfold alice response server
  congr 2 <;> ring

private noncomputable def recouple {p : ℕ} [Fact p.Prime] (a b b' : ZMod p)
    (h : a = b ↔ a = b') : Coins p ≃ Coins p :=
  if he : a = b then Equiv.refl _
  else (aliceEquiv a b he).trans (aliceEquiv a b' (fun ha => he (h.mpr ha))).symm

private theorem recouple_law {p : ℕ} [Fact p.Prime] (a b b' : ZMod p) (h : a = b ↔ a = b')
    (c : Coins p) : alice a b' (recouple a b b' h c) = alice a b c := by
  unfold recouple
  split
  next he => rw [← h.mp he,← he];rfl
  next he =>
    change (aliceEquiv a b' (fun h' => he (h.mpr h'))) ((aliceEquiv a b' (fun h' => he (h.mpr h'))).symm ((aliceEquiv a b he) c)) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- Alice's entire joint view for fresh masks depends on Bob only through
the vector of equality outcomes, including her own masks in every round. -/
theorem fresh_alice (p t : ℕ) [Fact p.Prime] (a b b' : Fin t → ZMod p)
    (h : ∀ i, a i = b i ↔ a i = b' i) :
    (Probability.PMF.uniformOfFintype (Fin t → Coins p)).map (fun c i => alice (a i) (b i) (c i)) =
    (Probability.PMF.uniformOfFintype (Fin t → Coins p)).map (fun c i => alice (a i) (b' i) (c i)) := by
  let E := Equiv.piCongrRight (fun i => recouple (a i) (b i) (b' i) (h i))
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv E,PMF.map_comp]
  congr 1
  funext c i
  exact (recouple_law _ _ _ (h i) (c i)).symm

end Foundations.ProximityComparison
