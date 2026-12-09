import Definitions.Def_Foundations_CW_Adder
import Definitions.Def_Foundations_AccumulatorPower
import Definitions.Def_Foundations_FDHImageProcessor
import Definitions.Def_Foundations_RSAFDHRangeROM

/-! # From a ROM digest to an RSA-FDH signature root
The tape reads the raw little-endian digest, adds one at the RSA modulus
width, and raises the resulting interval element to the supplied exponent.
The modular power handles nonunits as well as units. -/
namespace Foundations.RSAFDHRootMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM
open GGMHM GlueP ElGamalM
def code (L E n d : ℕ) : Prog 42 :=
  .prim (.copy 24 0) ⨾ .prim (.snoc 25 true) ⨾ CWA.addP L ⨾
  putW 3 (toBits L n) ⨾ putW 4 (toBits L 1) ⨾ putW 5 (toBits E d) ⨾ frmL 41 (L+E) [3,4,26,5]
theorem flags (L E n d : ℕ) : (code L E n d).LoopFree ∧ (code L E n d).CoinFree :=
  ⟨⟨trivial,trivial,CWA.lf_addP _,loopFree_putW ..,loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨CWA.cf_addP _,
      Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,
        Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,cf_frmL ..⟩⟩⟩⟩⟩⟩⟩
noncomputable def machine (L E n d : ℕ) :=
  (boundedM (code L E n d) L).andThenLin (AccumulatorPower.machine L E)
theorem prepared (L E n d : ℕ) (y : Word) (hy : y.length≤L) :
    (boundedM (code L E n d) L).run y = PMF.pure (AccumulatorPower.input L E n 1 (val y+1) d) := by
  rw [run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega)]
  simp only [code,run_seq,run_prim,Prim.apply]
  rw [CWA.run_addP _ _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore])]
  simp only [run_putW]
  rw [run_frmL 41 _ _ _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl|rfl <;>
      simp [inputStore,CarterWegman.addTag] <;> omega)]
  simp [inputStore,CarterWegman.addTag,CarterWegman.wordVal_eq_val,val_cons,AccumulatorPower.input]

theorem root (L E n d : ℕ) (y : Word) (hy : y.length≤L) (hn : n<2^L)
    (v : val y+1<n) (hd : d<2^E) :
    (machine L E n d).run y=PMF.pure (encodeTuple [toBits L ((val y+1)^d%n)]) := by
  rw [machine,Machine.run_andThenLin,prepared _ _ _ _ _ hy,PMF.pure_bind]
  simpa only [one_mul] using AccumulatorPower.run_machine L E n 1 (val y+1) d hn (by omega) v hd

theorem number {w : ℕ} (x : BitString w) : val (List.ofFn x)=(BitString.equivFin w x).val := by
  rw [←BitString.lsbValue_ofFn]
  generalize List.ofFn x=l
  induction l with
  | nil => rfl
  | cons b l ih => simp [BitString.lsbValue,val_cons,ih] <;> omega

theorem intervalRoot {n : ℕ} [NeZero n] (w L E d : ℕ) (hn : n<2^L) (hb : 2^w<n) (hd : d<2^E)
    (x : BitString w) :
    let a := ((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w x)).val
    (machine L E n d).run (List.ofFn x) = PMF.pure (encodeTuple [toBits L (a^d).val]) := by
  let v := (BitString.equivFin w x).val
  have hv := (BitString.equivFin w x).isLt
  have fit : v+1<n := by dsimp [v];omega
  have wl : w≤L := by by_contra! gt;have := Nat.pow_le_pow_right (by decide : 0<2) gt.le;omega
  rw [root L E n d _ (by simp [wl]) hn (by rw [number];exact fit) hd,number]
  dsimp only [RSAFDHRangeROM.rank,Equiv.coe_fn_symm_mk]
  simp only [←Nat.cast_pow,ZMod.val_natCast]

def budget (L E : ℕ) := 500000*((KM+6*3^42*65*241)*(100*(L+E+1))^2)*(RSATDF.FSI.costF*(L+E+1)^4)
theorem cost (L E n d : ℕ) : (machine L E n d).cost≤budget L E := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (AccumulatorPower.cost ..)
  apply Nat.mul_le_mul_left
  apply (cost_boundedM_le _ (flags ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,CWA.pcount_addP,pcount_putW,pcount_frmL];omega
end Foundations.RSAFDHRootMachine
