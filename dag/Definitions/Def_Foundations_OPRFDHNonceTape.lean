import Definitions.Def_Foundations_OPRFDHFinalHash
import Definitions.Def_Foundations_SubsetSumCoinTape
import CslibFrontier.Probability.StatisticalDistance.UniformMod

/-! # A bounded fair-coin machine for the packed pair of OPRF2 blinding exponents
The canonical packed integer is below (q−1)q. Its quotient and remainder
coordinates select a nonzero blinder and an additive mask. The tape machine
performs the modular reduction. The displayed error holds after arbitrary
malicious sender postprocessing of the unblinded response and its joint view. -/
namespace Foundations.OPRFDHNonceTape
open SigabaNeo Cslib Cslib.Probability.PMF SigabaNeo.Lattices.Algo OPRFDHTranscript OPRFDHSenderView

def modulus (q : ℕ) := (q-1)*q
noncomputable def machine (q w t : ℕ) := SubsetSumCoinTape.machine w (modulus q) t

private theorem nz (q : ℕ) [h : Fact q.Prime] : 0<modulus q :=
  Nat.mul_pos (by have := h.out.two_le; omega) h.out.pos

def nonzero (q : ℕ) [h : Fact q.Prime] : Fin (q-1) ≃ (ZMod q)ˣ where
  toFun j := Units.mk0 ((j.val+1 : ℕ) : ZMod q) (by
    have bound : j.val+1<q := by have := j.isLt;omega
    intro eq
    have hh := congrArg ZMod.val eq
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt bound,ZMod.val_zero] at hh; omega)
  invFun u := ⟨(u : ZMod q).val-1,by
    have := (u : ZMod q).val_lt
    have pos : 0<(u : ZMod q).val := Nat.pos_of_ne_zero (fun e => u.ne_zero (ZMod.val_injective q (by simpa using e)))
    omega⟩
  left_inv j := by
    apply Fin.ext
    have bound : j.val+1<q := by have := j.isLt;omega
    change (((j.val+1 : ℕ) : ZMod q).val-1)=j.val
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt bound]; omega
  right_inv u := by
    apply Units.ext
    have pos : 0<(u : ZMod q).val := Nat.pos_of_ne_zero (fun e => u.ne_zero (ZMod.val_injective q (by simpa using e)))
    change (((u : ZMod q).val-1+1 : ℕ) : ZMod q) = _
    rw [Nat.sub_add_cancel pos,ZMod.natCast_zmod_val]

private theorem val_eq (m : ℕ) [NeZero m] (x : ZMod m) :
    ((ZMod.finEquiv m).symm x).val=x.val := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => rfl

def unpack (q : ℕ) [Fact q.Prime] : Fin (modulus q) ≃ (ZMod q)ˣ × ZMod q :=
  finProdFinEquiv.symm.trans ((nonzero q).prodCongr (ZMod.finEquiv q).toEquiv)

def read (q : ℕ) [Fact q.Prime] (word : List Bool) :=
  unpack q ⟨val word % modulus q,Nat.mod_lt _ (nz q)⟩

noncomputable def nonces (q w t : ℕ) [Fact q.Prime] := ((machine q w t).run []).map (read q)

theorem distance (q w t : ℕ) [Fact q.Prime] (room : 2*modulus q≤2^w) :
    dist (nonces q w t) (uniformOfFintype ((ZMod q)ˣ × ZMod q)) ≤ (modulus q:ℝ)/2^t := by
  let m := modulus q
  letI : NeZero (modulus q) := ⟨(nz q).ne'⟩
  let e := (ZMod.finEquiv (modulus q)).toEquiv.symm.trans (unpack q)
  let U := uniformOfFintype (Fin (2^t))
  let μ := U.map fun x => (x.val : ZMod (modulus q))
  have eq : nonces q w t = μ.map e := by
    unfold nonces machine
    rw [SubsetSumCoinTape.raw _ _ _ room,PMF.map_comp]
    have comp (a : List Bool) : read q (toBits w (val a % modulus q)) = e (val a : ZMod (modulus q)) := by
      unfold read
      apply (unpack q).injective.eq_iff.mpr
      apply Fin.ext
      have small := Nat.mod_lt (val a) (nz q)
      change val (toBits w (val a % modulus q)) % modulus q = _
      rw [ModArith.toBits_lt_val (by omega),Nat.mod_eq_of_lt small]
      exact (ZMod.val_natCast (modulus q) (val a)).symm.trans (val_eq (modulus q) (val a)).symm
    change (BitString.uniformList t).map (fun a => read q (toBits w (val a % modulus q))) = _
    simp only [comp]
    change (BitString.uniformList t).map ((e ∘ Nat.cast) ∘ val) = _
    rw [← PMF.map_comp,DHM.map_val_uniformList]
    simp [μ,U,PMF.map_comp,Function.comp_def]
  rw [eq,← uniformOfFintype_map_equiv e]
  exact (dist_map_le _ _ _).trans (by simpa [μ,U] using
    dist_map_natCast_uniformOfFintype_le_div (2^t) (modulus q))

theorem joint_distance {V : Type} [Fintype V] (q w t : ℕ) [Fact q.Prime]
    (room : 2*modulus q≤2^w) (a k : ZMod q) (reply : ZMod q → PMF (V × ZMod q)) :
    let K := fun z : (ZMod q)ˣ × ZMod q =>
      (reply (blind a z.1 z.2)).map fun out => (out.1,unblind k out.2 z.1 z.2)
    dist ((nonces q w t).bind K) (ideal a k reply) ≤ (modulus q:ℝ)/2^t ∧
      (machine q w t).cost ≤ SubsetSumCoinTape.budget w t := by
  intro K
  refine ⟨?_,SubsetSumCoinTape.cost ..⟩
  rw [← joint]
  have same : (uniformOfFintype ((ZMod q)ˣ × ZMod q)).bind K = run a k reply := by
    rw [← uniformOfFintype_prod,PMF.bind_bind]
    simp only [PMF.bind_map]; rfl
  rw [← same]
  exact (dist_bind_le _ _ _).trans (distance q w t room)

end Foundations.OPRFDHNonceTape
