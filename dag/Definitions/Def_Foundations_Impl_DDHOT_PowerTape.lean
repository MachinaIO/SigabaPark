import Definitions.Def_Foundations_Impl_DDHOT_Reduction
import Definitions.Def_Foundations_ElGamal_Machines
import Definitions.Def_Foundations_GlueP

/-!
# Multiply-and-exponentiate instructions for the DDH OT machines

A padded group register has one extra high bit for ModArith's intermediate additions.
A power instruction preserves every register except its destination. Its exponent is
an arbitrary little-endian word, including all the receiver's original fair coins.
-/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open DHM SchnorrM SchnorrM.SchnorrImpl

def wide (P : DLog.ZpParams) (a : ZMod P.q) : List Bool :=
  toBits (DHImpl.W P) (P.g ^ a.val % P.p)

theorem period (P : DLog.ZpParams) (hv : P.Valid) (a : ℕ) :
    P.g ^ a % P.p = P.g ^ (a % P.q) % P.p := by
  simpa only [pow_one, one_mul, ← Nat.pow_mod] using dh_key hv.2.2.2.1 1 a

theorem padded (P : DLog.ZpParams) (hv : P.Valid) (a : ℕ) :
    P.elt a ++ [false] = wide P a := by
  apply eq_of_val_eq
  · simp [wide, DHImpl.W, ElGamalM.ElG.length_elt]
  · rw [val_append_false, ElGamalM.ElG.val_elt hv, wide, ModArith.toBits_lt_val,
      ZMod.val_natCast, period P hv a]
    exact (Nat.mod_lt _ hv.1.pos).trans (DHImpl.p_lt_W hv)

theorem low (P : DLog.ZpParams) (a : ZMod P.q) : (wide P a).take P.width = elt P a := by
  rw [wide, DHImpl.take_W, elt, DHImpl.elt_eq]

theorem pow_reg (P : DLog.ZpParams) (hv : P.Valid) (u : Fin 28 → Fin 42)
    (hu : Function.Injective u) (hsc : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (u i).val)
    (s : Store 42) (hB : Blank19 s) (seed base : ZMod P.q) (exp : List Bool)
    (hs : s (u 4) = wide P seed) (hb : s (u 1) = wide P base)
    (he : s (u 2) = exp) (hm : s (u 3) = DHImpl.Mw P) :
    run (map u ModArith.powModP) s = Function.update s (u 0)
      (wide P (seed + base * (val exp : ℕ))) := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  have vw (a : ZMod P.q) : val (wide P a) = P.g ^ a.val % P.p :=
    ModArith.toBits_lt_val ((Nat.mod_lt _ hv.1.pos).trans (DHImpl.p_lt_W hv))
  rw [run_pow hu hsc s hB P.p (hm ▸ DHImpl.val_Mw hv) (by simp [hm,DHImpl.Mw])
    (DHImpl.two_p_le hv) (by simp [hb,wide]) (by simp [hs,wide])
    (by rw [hb,vw]; exact Nat.mod_lt _ hv.1.pos) (by rw [hs,vw]; exact Nat.mod_lt _ hv.1.pos),
    hs,hb,he,vw,vw]
  congr 2
  calc
    _ = P.g ^ (seed.val + base.val * val exp) % P.p := by
      rw [pow_add, pow_mul]
      exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
    _ = _ := by
      rw [period P hv (seed.val + base.val * val exp)]
      simp [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]

end Foundations.DDHOT.Tape
