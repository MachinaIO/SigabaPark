import Definitions.Def_Foundations_BLSAggregateExtraction
import Definitions.Def_Foundations_BLSExtraction

/-! # Recovering the missing aggregate contribution from curve encodings

Two scalar-machine calls subtract the public correction point and divide
the result by the number of selected entries. Only the count is inverted. -/
namespace Foundations.BLSAggregateUnmask
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSExtraction
variable (P : Certified.Params)

def registers (m : ℕ) (base acc : Word) :=
  encodeTuple (CurveRound.registers P.val.curve P.val.q.log2 m (readPoint P base) (readPoint P acc))

theorem linear (m x y : ℕ) (hm : m<2^(P.val.q.log2+1)) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run
      (registers P m (P.val.g1 x) (P.val.g1 y)) = PMF.pure (P.val.g1 (y+m*x)) := by
  let C := P.val.curve
  have hc := valid P
  let _ : Fact C.p.Prime := ⟨hc.1⟩
  let G := CurveOrder.gen C hc
  have raw (n : ℕ) : point P n = CurveModel.raw C (n • G) := CurveOrder.scalar_gen C hc n
  have decode (n : ℕ) : readPoint P (P.val.g1 n) = point P n := read_encoded P _ (point_reduced P n)
  rw [registers,decode,decode,CurveScalar.run C hc.2.1 hc.2.2.2.1 _ _ _ _ hm
    (point_reduced P x) (point_reduced P y)]
  apply congrArg PMF.pure
  change C.encPoint (C.smulAux _ _ _ _) = C.encPoint (point P _)
  rw [raw x,raw y,CurveModel.raw_aux C hc.2.1 _ _ hm,smul_smul,←add_nsmul,←raw]

noncomputable def recover (d : ℕ) (agg known : Word) : PMF Word :=
  let M := (CurveScalar.machine P.val.curve P.val.q.log2).M
  (M.run (registers P (P.val.q-1) known agg)).bind fun w =>
    M.run (registers P ((d : ZMod P.val.q)⁻¹).val w (P.val.g1 0))

theorem recovered (d sig known a b : ℕ) (hd : 0<d) (hlt : d<P.val.q)
    (h : (sig : ZMod P.val.q) = d*(a*b)+known) :
    recover P d (P.val.g1 sig) (P.val.g1 known) = PMF.pure (P.val.g1 (a*b%P.val.q)) := by
  have hp := (Params.primes_of_check P.property.1).2
  let _ : Fact P.val.q.Prime := ⟨hp⟩
  let z := (d : ZMod P.val.q)⁻¹
  have hn : P.val.q-1 < 2^(P.val.q.log2+1) := (Nat.sub_le _ _).trans_lt Nat.lt_log2_self
  have hz : z.val < 2^(P.val.q.log2+1) := (ZMod.val_lt _).trans Nat.lt_log2_self
  rw [recover,linear P _ _ _ hn,PMF.pure_bind,linear P _ _ _ hz]
  apply congrArg PMF.pure
  apply (CurveOrder.encoded_eq P.val.curve (valid P) _ _).mpr
  apply (ZMod.natCast_eq_natCast_iff' _ _ P.val.q).mp
  simp only [zero_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp.one_le,Nat.cast_one,
    ZMod.natCast_self,zero_sub,ZMod.natCast_mod,ZMod.natCast_zmod_val]
  have ex := extract d hd hlt ((a:ZMod P.val.q)*b) (known:ZMod P.val.q) (sig:ZMod P.val.q) h
  rw [div_eq_mul_inv] at ex
  linear_combination ex

end Foundations.BLSAggregateUnmask
