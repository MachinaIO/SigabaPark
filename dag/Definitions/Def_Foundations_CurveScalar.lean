import Definitions.Def_Foundations_CurveRound
import Definitions.Def_Foundations_CurveRepeat

/-! # Compiled scalar multiplication with an optional initial point
A single copy of the complete addition-and-doubling round is re-entered for
each scalar bit. The input is the triple of a fixed-width scalar, a base
point and an initial accumulator. The output is a single public point word.
-/
namespace Foundations.CurveScalar
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires CurvePoint CurveAffine CurveRound CurveRepeat

structure State (P : EC) (T : ℕ) where
  n : ℕ
  U : Pt
  B : Pt
  small : n<2^(T+1)
  base : reduced P U
  acc : reduced P B

def next (P : EC) (T : ℕ) (hp : 0<P.p) (s : State P T) : State P T :=
  ⟨s.n/2,P.add s.U s.U,if s.n%2=1 then P.add s.B s.U else s.B,
    (Nat.div_le_self ..).trans_lt s.small,add_reduced _ hp _ _ s.base s.base,
    by split <;> first | exact add_reduced _ hp _ _ s.acc s.base | exact s.acc⟩

def encode (P : EC) (T : ℕ) (s : State P T) := encodeTuple (registers P T s.n s.U s.B)
def capacity (P : EC) (T : ℕ) := bytes (slots P T)
theorem length_encode (P : EC) (T : ℕ) (s : State P T) : (encode P T s).length=capacity P T := by
  rw [encode,enc_len,CurveRound.lens];rfl

theorem aux_zero (P : EC) (k : ℕ) (U B : Pt) : P.smulAux k U 0 B=B := by
  cases k <;> simp [DLog.ECParams.smulAux]

theorem iter_acc (P : EC) (T : ℕ) (hp : 0<P.p) (K : ℕ) (s : State P T) :
    (advance (next P T hp) K s).B=P.smulAux K s.U s.n s.B := by
  induction K generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [advance,ih]
    by_cases z : s.n=0
    · simp [next,z,aux_zero,DLog.ECParams.smulAux]
    · simp only [DLog.ECParams.smulAux,z,ite_false];rfl

theorem enough (P : EC) (k j : ℕ) (n : ℕ) (hk : n<2^k) (hj : n<2^j) (U B : Pt) :
    P.smulAux k U n B=P.smulAux j U n B := by
  induction k generalizing j n U B with
  | zero =>
    have h : n=0 := by simpa using hk
    simp [h,aux_zero]
  | succ k ih =>
    cases j with
    | zero =>
      have h : n=0 := by simpa using hj
      simp [h,aux_zero]
    | succ j =>
      by_cases h : n=0
      · simp [h,aux_zero]
      · simp only [DLog.ECParams.smulAux,h,ite_false]
        exact ih j _ (by rw [pow_succ] at hk;omega) (by rw [pow_succ] at hj;omega) _ _

noncomputable def loop (P : EC) (T : ℕ) :=
  repeatStage (roundM P T) (capacity P T) (T+1)
noncomputable def wrap (P : EC) (T : ℕ) := route (slots P T) (.framed .input)
noncomputable def project (P : EC) (T : ℕ) := route (slots P T) (.reg 2)
noncomputable def machine (P : EC) (T : ℕ) :=
  ShamirRoot.seq (wrap P T) (ShamirRoot.seq (loop P T) (project P T))
noncomputable def bound (P : EC) (T : ℕ) :=
  let L := capacity P T
  let R := (keep L).M
  let Q := (unwrap L).M
  500000*(wrap P T).bound*(500000*(MLoop.loopC R Q (2*L+1) (T+1)*(roundM P T).bound^6)*(project P T).bound)

theorem machine_cost (P : EC) (T : ℕ) : (machine P T).M.cost≤bound P T := (machine P T).cost

theorem run (P : EC) (hp : 3<P.p) (ha : P.a<P.p) (T n : ℕ) (U B : Pt)
    (hn : n<2^(T+1)) (hU : reduced P U) (hB : reduced P B) :
    (machine P T).M.run (encodeTuple (registers P T n U B))=PMF.pure (P.encPoint (P.smulAux (T+1) U n B)) := by
  let s : State P T := ⟨n,U,B,hn,hU,hB⟩
  have hpos : 0<P.p := by omega
  let step := next P T hpos
  have first : (wrap P T).M.run (encode P T s)=PMF.pure (encodeTuple [encode P T s]) :=
    (route_run _ _ _ (CurveRound.lens P T n U B)).trans (by simp [eval,frame_id,encode,registers,s,encodeTuple_cons,encodeTuple_nil])
  have sub := run_repeat (roundM P T) (capacity P T) (T+1) (encode P T) step (length_encode P T)
    (fun u => step_run P hp ha T u.n u.U u.B u.small u.base u.acc) s
  let r := advance step (T+1) s
  have fin : (project P T).M.run (encode P T r)=PMF.pure (P.encPoint r.B) :=
    (route_run _ _ _ (CurveRound.lens P T r.n r.U r.B)).trans (by rfl)
  exact (followed _ _ _ _ first).trans ((followed _ _ _ _ sub).trans (fin.trans (by
    rw [show r.B=P.smulAux (T+1) U n B from iter_acc P T hpos (T+1) s])))

theorem performance (P : EC) (h : P.Valid) (T n : ℕ) (U : Pt) (hn : n<2^(T+1)) (hU : reduced P U) :
    (machine P T).M.cost≤bound P T ∧
    (machine P T).M.run (encodeTuple (registers P T n U none))=PMF.pure (P.encPoint (P.smul n U)) := by
  refine ⟨machine_cost P T,?_⟩
  exact (run P h.2.1 h.2.2.2.1 T n U none hn hU trivial).trans
    (congrArg (fun z => PMF.pure (P.encPoint z)) (enough P (T+1) (n.log2+1) n hn Nat.lt_log2_self U none))
end Foundations.CurveScalar
