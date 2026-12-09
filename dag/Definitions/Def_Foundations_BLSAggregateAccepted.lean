import Definitions.Def_Foundations_BLSAggregateWire
import Definitions.Def_Foundations_BLSAggregateProgramming

/-! # Extraction against the aggregate verification equation -/
namespace Foundations.BLSAggregateAccepted
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSAggregateROM BLSAggregateExtraction
open BLSAggregateWire BLSAggregateProgramming
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params)
local instance prime : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

abbrev Submitted (P : Certified.Params) (I : Type) := (Key P × I) × Word

def field (s : Scalar P) : F P := s.val

theorem asScalar (s : Scalar P) : (field P s).val = s.val := by
  rw [field,ZMod.val_natCast,Nat.mod_eq_of_lt s.isLt]

def table (pop : Bool) (a b : Scalar P) (marks : I → Bool) (H : Hash (I:=I) P) :=
  BLSSimulation.shifted P b (messageMarks P pop a marks) H

def popTable (a b : Scalar P) (J : PopHash P) := BLSSimulation.shifted P b (possessionMarks P a) J

noncomputable def witness (pop : Bool) (a b : Scalar P) (marks : I → Bool)
    (H : Hash (I:=I) P) (J : PopHash P) (s : Submitted P I) : Row P.val.q :=
  let k := s.1.1
  let x := field P (exponentOf P k)
  ⟨decide (k = key P a),marks s.1.2,x,field P (digest P pop H k s.1.2),field P (J k),
    if pop then x*field P (popTable P a b J k) else 0⟩

theorem shifted_field (b r : Scalar P) (m : Bool) :
    field P (exponent P b (m,r)) = field P r + (if m then field P b else 0) := by
  cases m <;> simp [field,exponent,Fin.val_add,ZMod.natCast_mod]

theorem valid (pop : Bool) (a b : Scalar P) (marks : I → Bool) (H : Hash (I:=I) P)
    (J : PopHash P) (s : Submitted P I) :
    Valid (field P a) (field P b) pop (witness P pop a b marks H J s) := by
  constructor
  · intro h
    have hk : s.1.1 = key P a := of_decide_eq_true h
    simp [witness,hk,BLSKeyEncoding.read_honest]
  · intro hp hk _
    have he : s.1.1 ≠ key P a := of_decide_eq_false hk
    simp [witness,hp,popTable,BLSSimulation.shifted,shifted_field,possessionMarks,he,add_comm]

theorem term_eq (pop : Bool) (a b : Scalar P) (marks : I → Bool)
    (H : Hash (I:=I) P) (J : PopHash P) (s : Submitted P I) :
    term (field P b) pop (witness P pop a b marks H J s) =
      (contribution P pop (table P pop a b marks H) s.1 : F P) := by
  rw [BLSAggregateROM.contribution,Nat.cast_mul]
  change _ = field P (digest P pop (table P pop a b marks H) s.1.1 s.1.2) *
    field P (exponentOf P s.1.1) <;> try rfl
  simp [term,witness,embedded,table,digest,BLSSimulation.shifted,shifted_field,message_rule,mul_comm]

def wire (pop : Bool) (pk : Word) (marks : I → Bool) (H : Hash (I:=I) P)
    (J : PopHash P) (s : Submitted P I) : Wire P :=
  ⟨decide (s.1.1.val = pk),marks s.1.2,s.1.1.val,field P (digest P pop H s.1.1 s.1.2),
    field P (J s.1.1),if pop then s.2 else P.val.g1 0⟩

theorem accepted_word (pop : Bool) (a b : Scalar P) (marks : I → Bool) (H : Hash (I:=I) P)
    (J : PopHash P) (ss : List (Submitted P I)) (sig : Word)
    (h : aggregateAccepts P pop (table P pop a b marks H) (ss.map Prod.fst) sig) :
    sig = group P (((ss.map (witness P pop a b marks H J)).map (term (field P b) pop)).sum) := by
  rw [(aggregate_verification_iff ..).mp h,canonical P]
  clear h
  congr 1
  induction ss with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,term_eq,ZMod.natCast_mod,Nat.cast_add] at ih ⊢
    rw [ih]

theorem encoded (pop : Bool) (a b : Scalar P) (marks : I → Bool) (H : Hash (I:=I) P)
    (J : PopHash P) (s : Submitted P I)
    (hp : pop = true → BLSArithmetic.Accepts P (exponentOf P s.1.1) (popTable P a b J s.1.1) s.2) :
    encode P (witness P pop a b marks H J s) = wire P pop (key P a).val marks H J s := by
  have key_eq : P.val.g2 (exponentOf P s.1.1).val = s.1.1.val :=
    (Finset.mem_image.mp s.1.1.property).choose_spec.2
  have eq : (s.1.1 = key P a) ↔ (s.1.1.val = (key P a).val) := Subtype.ext_iff
  have he : decide (s.1.1 = key P a) = decide (s.1.1.val = (key P a).val) := by
    by_cases hk : s.1.1 = key P a
    · simp only [hk,decide_true]
    · simp only [hk,decide_false,show s.1.1.val ≠ (key P a).val from fun hh => hk (eq.mpr hh)]
  cases pop
  · simp only [encode,witness,wire,he,asScalar,key_eq,Bool.false_eq_true,ite_false,ZMod.val_zero]
  · have sig := (honest_signature P _ _ _).mp (hp rfl)
    simp only [encode,witness,wire,he,asScalar,key_eq,ite_true,ZMod.val_mul,sig]
    rw [Nat.mul_comm]

theorem extract_accepted (pop : Bool) (T : BLSArithmetic.Transfer P) (a b : Scalar P)
    (marks : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) (ss : List (Submitted P I)) (sig : Word)
    (accepts : aggregateAccepts P pop (table P pop a b marks H) (ss.map Prod.fst) sig)
    (proofs : ∀ s ∈ ss, pop = true →
      BLSArithmetic.Accepts P (exponentOf P s.1.1) (popTable P a b J s.1.1) s.2)
    (marked : ∃ s ∈ ss, s.1.1 = key P a ∧ marks s.1.2 = true)
    (bounded : ss.length<P.val.q) :
    extractWire P T pop (ss.map (wire P pop (key P a).val marks H J)) sig =
      PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  let rs := ss.map (witness P pop a b marks H J)
  have enc : rs.map (encode P) = ss.map (wire P pop (key P a).val marks H J) := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun s hs => encoded P pop a b marks H J s (proofs s hs)
  rw [←enc,accepted_word P pop a b marks H J ss sig accepts]
  have hw := extract_law P T pop rs (field P a) (field P b) (by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact valid P pop a b marks H J s) (by
    obtain ⟨s,hs,hk,hm⟩ := marked
    exact ⟨_,List.mem_map_of_mem hs,by simp [selected,witness,hk,hm]⟩) (by simpa [rs] using bounded)
  simpa only [group,ZMod.val_mul,asScalar,rs] using hw

end Foundations.BLSAggregateAccepted
