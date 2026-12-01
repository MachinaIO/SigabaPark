import Definitions.Def_Foundations_ThresholdBLSTwistRound
import Definitions.Def_Foundations_CurveRepeat

/-! A single finite-clock G2 scalar multiplication and accumulation tape. -/
namespace Foundations.ThresholdBLSTwistScalar
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing
open RSAHashStages RSAHashWires ShamirRoot CurveRepeat ThresholdBLSTwistCurve ThresholdBLSTwistRound
variable (P : Certified.Params) (T : ℕ)
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
structure State where
  n : ℕ
  base : Pt P
  acc : Pt P
  small : n<2^(T+1)

noncomputable def next (s : State P T) : State P T :=
  ⟨s.n/2,s.base+s.base,if s.n%2=1 then s.acc+s.base else s.acc,(Nat.div_le_self ..).trans_lt s.small⟩

def encode (s : State P T) := encodeTuple (registers P T s.n (raw P s.base) (raw P s.acc))
def capacity := bytes (slots P T)

theorem length_encode (s : State P T) : (encode P T s).length=capacity P T := by
  rw [encode,enc_len,lens];rfl

theorem step (s : State P T) : (roundM P T).M.run (encode P T s)=PMF.pure (encode P T (next P T s)) := by
  have h := step_run P T s.n _ _ s.small (canonical P s.base) (canonical P s.acc)
  by_cases b : s.n%2=1 <;> simpa [encode,next,b,addition] using h

theorem final_acc (k : ℕ) (s : State P T) (small : s.n<2^k) :
    (advance (next P T) k s).acc = s.acc+s.n • s.base := by
  induction k generalizing s with
  | zero =>
    have z : s.n=0 := by simpa using small
    simp [advance,z]
  | succ k ih =>
    rw [advance,ih]
    · have splitN := Nat.mod_add_div s.n 2
      have two : (s.n/2) • (s.base+s.base)=(2*(s.n/2)) • s.base := by
        rw [two_mul,add_nsmul,nsmul_add]
      simp only [next,two]
      conv_rhs => rw [←splitN,add_nsmul]
      by_cases b : s.n%2=1
      · simp [b,add_assoc]
      · have z : s.n%2=0 := by omega
        simp [z]
    · change s.n/2<2^k
      rw [pow_succ] at small
      omega

noncomputable def machine :=
  let ks := slots P T
  ShamirRoot.seq (route ks (.framed .input))
    (ShamirRoot.seq (repeatStage (roundM P T) (capacity P T) (T+1)) (route ks (.reg 2)))

theorem run (n : ℕ) (u b : Pt P) (hn : n<2^(T+1)) :
    (machine P T).M.run (encodeTuple (registers P T n (raw P u) (raw P b)))=
      PMF.pure (P.val.encTwist (raw P (b+n • u))) := by
  let s : State P T := ⟨n,u,b,hn⟩
  let z := advance (next P T) (T+1) s
  have a : (route (slots P T) (.framed .input)).M.run (encode P T s)=PMF.pure (encodeTuple [encode P T s]) :=
    (route_run _ _ _ (lens P T n (raw P u) (raw P b))).trans (by simp [eval,frame_id,encode,s,encodeTuple_cons,encodeTuple_nil])
  have h := run_repeat (roundM P T) (capacity P T) (T+1) (encode P T) (next P T)
    (length_encode P T) (step P T) s
  have proj := route_run (slots P T) (.reg 2) _ (lens P T z.n (raw P z.base) (raw P z.acc))
  exact (followed _ _ _ _ a).trans ((followed _ _ _ _ h).trans (proj.trans (by
    change PMF.pure (P.val.encTwist (raw P z.acc))=_
    rw [show z.acc=b+n • u from final_acc P T _ s hn])))

end Foundations.ThresholdBLSTwistScalar
