import Definitions.Def_Foundations_BLSGroupROM
import Definitions.Def_Foundations_CurveOrder

/-!
# BLS signing arithmetic and aggregate extraction

On a certified base curve, the scalar-multiplication machine used after a
hash reply computes a signature on the actual curve point. The public hash
reply contains only that point. Its exponent occurs only in the correctness
statement. The scalar-field extraction identities are the arithmetic steps
of Boneh–Shoup Theorem 15.2, including the nonzero multiplicity condition.
-/
namespace Foundations.BLSArithmetic
open SigabaNeo Pairing

variable (P : Certified.Params)

theorem valid : P.val.curve.Valid := (Pairing.Params.orders_of_check P.property.1).1

def point (r : ℕ) := P.val.curve.smul r P.val.curve.gen

theorem scalar_point (a r : ℕ) :
    P.val.curve.smul a (point P r) = point P (a*r) := by
  let C := P.val.curve
  have hC := valid P
  let _ : Fact C.p.Prime := ⟨hC.1⟩
  let G := CurveOrder.gen C hC
  change C.smul a (C.smul r C.gen) = C.smul (a*r) C.gen
  rw [CurveOrder.scalar_gen C hC r, CurveOrder.scalar_gen C hC (a*r)]
  change C.smulAux (a.log2+1) (CurveModel.raw C (r • G)) a (CurveModel.raw C 0) = _
  rw [CurveModel.raw_aux C hC.2.1 _ _ Nat.lt_log2_self, zero_add, smul_smul]

theorem point_reduced (r : ℕ) : CurvePoint.reduced P.val.curve (point P r) := by
  let C := P.val.curve
  have h := valid P
  let _ : Fact C.p.Prime := ⟨h.1⟩
  change CurveModel.canonical C (C.smul r C.gen)
  rw [CurveOrder.scalar_gen C h r]
  exact CurveModel.raw_canonical C _

/-- Tape calling convention: scalar bits, the public hash point, and infinity. -/
theorem sign_core (a : BLSGroupROM.Scalar P) (r : ℕ) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.cost ≤
      CurveScalar.bound P.val.curve P.val.q.log2 ∧
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run
      (encodeTuple (CurveRound.registers P.val.curve P.val.q.log2 a.val (point P r) none)) =
        PMF.pure (P.val.g1 (a.val*r%P.val.q)) := by
  obtain ⟨hc,hr⟩ := CurveScalar.performance P.val.curve (valid P) P.val.q.log2 a.val
    (point P r) (a.isLt.trans Nat.lt_log2_self) (point_reduced P r)
  refine ⟨hc,hr.trans ?_⟩
  rw [scalar_point]
  apply congrArg PMF.pure
  exact (CurveOrder.encoded_eq P.val.curve (valid P) _ _).mpr (Nat.mod_mod _ _).symm

/-- A marked forgery signs [r+β]G1. Starting the curve machine with that
forged point as accumulator and [α]G1 as base removes the known mask
using scalar q−r. The input does not contain α or β as scalars. -/
theorem extract_core (a b r : BLSGroupROM.Scalar P) (forgery : Pairing.BasePoint)
    (hforgery : forgery = point P ((a.val*(r.val+b.val))%P.val.q)) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.cost ≤ CurveScalar.bound P.val.curve P.val.q.log2 ∧
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run
      (encodeTuple (CurveRound.registers P.val.curve P.val.q.log2
        (P.val.q-r.val) (point P a.val) forgery)) =
      PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  subst forgery
  let C := P.val.curve
  let q := P.val.q
  let v := a.val*(r.val+b.val)%q
  let n := q-r.val
  have hc := valid P
  let _ : Fact C.p.Prime := ⟨hc.1⟩
  let G := CurveOrder.gen C hc
  have hn : n < 2^(q.log2+1) := lt_of_le_of_lt (Nat.sub_le q r.val) Nat.lt_log2_self
  refine ⟨CurveScalar.machine_cost _ _,?_⟩
  have law := CurveScalar.run C hc.2.1 hc.2.2.2.1 q.log2 n (point P a.val) (point P v)
    hn (point_reduced P _) (point_reduced P _)
  refine law.trans (congrArg PMF.pure ?_)
  have raw (k : ℕ) : point P k = CurveModel.raw C (k • G) := CurveOrder.scalar_gen C hc k
  rw [raw a.val, raw v, CurveModel.raw_aux C hc.2.1 _ _ hn, smul_smul, ← add_nsmul]
  change C.encPoint (CurveModel.raw C ((v+n*a.val) • G)) = C.elt _
  rw [← CurveOrder.scalar_gen C hc]
  apply (CurveOrder.encoded_eq C hc _ _).mpr
  apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
  dsimp only [v,n]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt r.isLt)]
  simp only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,zero_sub]
  ring

/-- Verification checks subgroup membership of the supplied signature through
its canonical encoding. The pairing on the right uses the actual public key. -/
def Accepts (a r : Fin P.val.q) (sig : List Bool) : Prop :=
  ∃ s : Fin P.val.q, sig = P.val.g1 s.val ∧
    P.val.pair (point P s.val) P.val.gen2 =
      P.val.pair (point P r.val) (P.val.smul2 a.val P.val.gen2)

/-- The exact target power comparisons needed for a unique signature. This
finite predicate isolates the missing bridge from the tower arithmetic's
order checks to periodic and distinct target powers. -/
def TargetFaithful : Prop :=
  ∀ s r a : Fin P.val.q, P.val.pow P.val.gtGen s.val = P.val.pow P.val.gtGen (r.val*a.val) ↔
    s.val = r.val*a.val%P.val.q

theorem gen2_one : P.val.smul2 1 P.val.gen2 = P.val.gen2 := by
  simp [Pairing.Params.smul2, Pairing.binary, DLog.bitsLE, List.ofFn_succ, Pairing.Params.add2]

theorem verification_iff (hf : TargetFaithful P) (a r : Fin P.val.q) (sig : List Bool) :
    Accepts P a r sig ↔ sig = P.val.g1 (r.val*a.val%P.val.q) := by
  have hq := (Pairing.Params.primes_of_check P.property.1).2
  let one : Fin P.val.q := ⟨1,hq.one_lt⟩
  have left (s : Fin P.val.q) : P.val.pair (point P s.val) P.val.gen2 =
      P.val.pow P.val.gtGen s.val := by
    simpa only [point,one,gen2_one,Nat.mul_one] using P.property.2 s one
  have right : P.val.pair (point P r.val) (P.val.smul2 a.val P.val.gen2) =
      P.val.pow P.val.gtGen (r.val*a.val) := P.property.2 r a
  constructor
  · rintro ⟨s,hs,he⟩
    rw [left, right] at he
    rw [hs, (hf s r a).mp he]
  · intro he
    let s : Fin P.val.q := ⟨r.val*a.val%P.val.q,Nat.mod_lt _ hq.pos⟩
    refine ⟨s,he,?_⟩
    rw [left,right]
    exact (hf s r a).mpr rfl

theorem toy_target_faithful : TargetFaithful Certified.toy := by
  unfold TargetFaithful
  decide +kernel

/-- The generator-preserving map used by both parts of book Theorem 15.2.
The machine runs on a public G2 word alone. -/
structure Transfer where
  machine : Machine
  run : ∀ a : Fin P.val.q, machine.run (P.val.g2 a.val) = PMF.pure (P.val.g1 a.val)

section Extraction

variable {q : ℕ} [Fact q.Prime]

/-- Remove the mask from an embedded signature. -/
theorem unmask (a b r : ZMod q) : a*(r+b) - a*r = a*b := by ring

/-- Recover a contribution for a foreign key sharing the forged message
from its verified proof of possession (Theorem 15.2(b), type III). -/
theorem pop_contribution (x b z pop : ZMod q) (h : pop = x*(b+z)) :
    pop - x*z = x*b := by rw [h]; ring

/-- Cancel all known terms and the multiplicity of the chosen forgery. -/
theorem extract (d : ℕ) (hd : 0 < d) (hlt : d < q) (solution known agg : ZMod q)
    (h : agg = d*solution + known) : (agg-known)/(d : ZMod q) = solution := by
  have hn : (d : ZMod q) ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d q).mp hz)
    omega
  apply (div_eq_iff hn).mpr
  rw [h]
  ring

end Extraction
end Foundations.BLSArithmetic
