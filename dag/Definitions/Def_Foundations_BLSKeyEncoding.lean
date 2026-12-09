import Definitions.Def_Foundations_BLSAggregateCorrect

/-! # The bare public-key word determines its scalar in a certified pairing

This uniqueness is used only to identify equal keys in a game proof.
The transfer machine acts directly on the supplied group-element word. -/
namespace Foundations.BLSKeyEncoding
open SigabaNeo Pairing BLSArithmetic BLSGroupROM BLSAggregateROM
variable (P : Certified.Params)
def good (x : F2) := x.1<P.val.p ∧ x.2<P.val.p
def canonical : TwistPoint → Prop
  | none => True
  | some (x,y) => good P x ∧ good P y

theorem gen : canonical P P.val.gen2 := by
  have h := P.property.1
  simp only [Params.check,Bool.and_eq_true] at h
  have ht := h.1.2
  simp only [Params.twistOK,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true,
    F2.reduced,decide_eq_true_eq] at ht
  exact ⟨ht.1.1.1.1.1.2.2.1, ht.1.1.1.1.1.2.2.2⟩

theorem closed (u v : TwistPoint) (hu : canonical P u) (hv : canonical P v) :
    canonical P (P.val.add2 u v) := by
  have hp := (Params.primes_of_check P.property.1).1.pos
  cases u with
  | none => exact hv
  | some u =>
    cases v with
    | none => exact hu
    | some v =>
      rcases u with ⟨x,y⟩
      rcases v with ⟨z,t⟩
      simp only [Params.add2]
      split
      · trivial
      · exact ⟨⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩,⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩⟩

theorem scalar (s : ℕ) : canonical P (P.val.smul2 s P.val.gen2) := by
  let step := fun (u : TwistPoint) (b : Bool) =>
    if b then P.val.add2 (P.val.add2 u u) P.val.gen2 else P.val.add2 u u
  have loop (bs : List Bool) (u : TwistPoint) (h : canonical P u) : canonical P (bs.foldl step u) := by
    induction bs generalizing u with
    | nil => exact h
    | cons b bs ih =>
      apply ih
      cases b
      · exact closed P u u h h
      · exact closed P _ _ (closed P u u h h) (gen P)
  exact loop _ none trivial

theorem splitEq {a b c d : List Bool} (hl : a.length=c.length) (h : a++b=c++d) :
    a=c ∧ b=d := by
  constructor
  · have t := congrArg (List.take a.length) h
    rw [List.take_append_length,hl,List.take_append_length] at t
    exact t
  · have t := congrArg (List.drop a.length) h
    rw [List.drop_append_length,hl,List.drop_append_length] at t
    exact t

theorem enc2_inj (u v : F2) (hu : good P u) (hv : good P v) (eq : P.val.enc2 u=P.val.enc2 v) : u=v := by
  have bits {x y : ℕ} (hx : x<P.val.p) (hy : y<P.val.p)
      (h : DLog.bitsLE P.val.curve.width x = DLog.bitsLE P.val.curve.width y) : x=y := by
    have bound (z : ℕ) (hz : z < P.val.p) : z < 2^P.val.curve.width := hz.trans Nat.lt_log2_self
    have hh := congrArg SigabaNeo.Lattices.Algo.val h
    simpa only [DHM.bitsLE_eq_toBits,ModArith.toBits_lt_val (bound x hx),
      ModArith.toBits_lt_val (bound y hy)] using hh
  have h := splitEq (a:=DLog.bitsLE P.val.curve.width u.1) (c:=DLog.bitsLE P.val.curve.width v.1)
    (by simp [DLog.bitsLE]) eq
  exact Prod.ext (bits hu.1 hv.1 h.1) (bits hu.2 hv.2 h.2)

theorem encoding (u v : TwistPoint) (hu : canonical P u) (hv : canonical P v)
    (eq : P.val.encTwist u=P.val.encTwist v) : u=v := by
  cases u <;> cases v <;> simp_all only [Params.encTwist,List.cons.injEq,false_and,and_true,
    true_and,Bool.false_eq_true,Bool.true_eq_false,Option.some.injEq]
  rename_i x y
  have h := splitEq (a:=P.val.enc2 x.1) (c:=P.val.enc2 y.1) (by simp [Params.enc2,DLog.bitsLE]) eq
  exact Prod.ext (enc2_inj P _ _ hu.1 hv.1 h.1) (enc2_inj P _ _ hu.2 hv.2 h.2)

theorem unique (a b : Scalar P) (eq : P.val.g2 a.val = P.val.g2 b.val) : a=b := by
  have same := encoding P _ _ (scalar P a.val) (scalar P b.val) eq
  let one : Scalar P := ⟨1,(Params.primes_of_check P.property.1).2.one_lt⟩
  have pa := P.property.2 one a
  have pb := P.property.2 one b
  rw [same] at pa
  have h := (Target.powers_eq_iff _ P.property.1 _ _).mp (pa.symm.trans pb)
  exact Fin.ext (by simpa [one,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using h)

theorem read_honest (a : Scalar P) : exponentOf P (key P a) = a := by
  apply unique P
  exact (Finset.mem_image.mp (key P a).property).choose_spec.2

theorem parse_public_key (pop : Bool) (J : PopHash P) (a : Scalar P) :
    parseKey P pop J (publicKey P pop J a) = some (key P a) := by
  have read : readKey P (key P a).val = some (key P a) := by
    simp [readKey,(key P a).property]
  have accepted := (honest_signature P a (J (key P a)) _).mpr
    (congrArg (fun n => P.val.g1 (n%P.val.q)) (Nat.mul_comm a.val (J (key P a)).val))
  have parse (u v : List Bool) : decodeArgs 2 (encodeTuple [u,v]) = some [u,v] := CPACipher.decodeArgs_encodeTuple [u,v]
  cases pop <;> simp [parseKey,publicKey,read,read_honest,accepted,parse]

theorem honest_contribution {I : Type} (pop : Bool) (H : Hash (I := I) P) (a : Scalar P) (m : I) :
    contribution P pop H (key P a,m) = (digest P pop H (key P a) m).val*a.val := by
  simp [contribution,read_honest]

/-- Sum already-hashed signatures with actual base-curve addition. -/
def combine (sigs : List BasePoint) := P.val.curve.encPoint (sigs.foldl P.val.curve.add none)

theorem combine_points (xs : List ℕ) :
    combine P (xs.map (point P)) = P.val.g1 (xs.sum%P.val.q) := by
  let C := P.val.curve
  have hc := valid P
  let _ : Fact C.p.Prime := ⟨hc.1⟩
  let G := CurveOrder.gen C hc
  have raw (n : ℕ) : point P n = CurveModel.raw C (n • G) := CurveOrder.scalar_gen C hc n
  have add (s n : ℕ) : C.add (point P s) (point P n) = point P (s+n) := by
    rw [raw,raw,CurveModel.raw_add C hc.2.1,←add_nsmul,←raw]
  have loop (ys : List ℕ) (s : ℕ) :
      (ys.map (point P)).foldl C.add (point P s) = point P (s+ys.sum) := by
    induction ys generalizing s with
    | nil => simp
    | cons n ys ih => simp only [List.map_cons,List.foldl_cons,add,ih,List.sum_cons,Nat.add_assoc]
  have zero : point P 0 = none := by rw [raw,zero_nsmul]; rfl
  unfold combine
  rw [←zero,loop,zero_add]
  exact (CurveOrder.encoded_eq C hc _ _).mpr (Nat.mod_mod _ _).symm

theorem combine_verified {I : Type} (pop : Bool) (H : Hash (I := I) P) (xs : List (Key P × I)) :
    aggregateAccepts P pop H xs (combine P (xs.map (fun km => point P (contribution P pop H km)))) := by
  rw [aggregate_verification_iff]
  simpa only [List.map_map,Function.comp_def] using combine_points P (xs.map (contribution P pop H))

end Foundations.BLSKeyEncoding
