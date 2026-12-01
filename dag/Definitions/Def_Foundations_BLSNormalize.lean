import Definitions.Def_Foundations_BLSQuotaPorts
import Definitions.Def_Foundations_BLSFinalCurve

/-! # Normalize an arbitrary forged point word before native extraction -/
namespace Foundations.BLSNormalize
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Cslib Pairing BLSGroupROM BLSArithmetic
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot

def digit (r : Fin 40) (j : ℕ) := test r j (lit [true]) (lit [false])
def digits (r : Fin 40) (off : ℕ) : ℕ → Writer
  | 0 => lit []
  | n+1 => cat (digit r off) (digits r (off+1) n)

theorem bits_cons (n : ℕ) (b : Bool) (s : List Bool) :
    toBits (n+1) (val (b::s))=b::toBits n (val s) := by
  cases b <;> simp [toBits]
  congr 1; omega

theorem bits_head (n : ℕ) (s : List Bool) :
    toBits (n+1) (val s) = hd s :: toBits n (val s.tail) := by
  cases s with
  | nil => simp [toBits,hd]
  | cons b s => exact bits_cons .. 

theorem digits_value (r : Fin 40) (off n : ℕ) (e : Env) :
    (digits r off n).value e = toBits n (val ((e r).drop off)) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [bits_head]
    simp only [digits,cat,digit,test,lit,ih]
    rw [List.tail_drop]
    cases hd ((e r).drop off) <;> rfl

theorem low (n : ℕ) (w : List Bool) : toBits n (val (w.take n))=toBits n (val w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [List.take_succ_cons,bits_cons,ih]

def writer (w : ℕ) (r : Fin 40) :=
  test r 0 (cat (lit [true]) (cat (digits r 1 w) (digits r (1+w) w)))
    (lit (false::List.replicate (2*w) false))

theorem point (P : Certified.Params) (r : Fin 40) (e : Env) :
    (writer P.val.curve.width r).value e=P.val.curve.encPoint (BLSExtraction.readPoint P (e r)) := by
  simp only [writer,test,cat,lit,digits_value,List.drop_zero]
  cases h : e r with
  | nil => rfl
  | cons b rest =>
    cases b
    · rfl
    · simp [hd,BLSExtraction.readPoint,DLog.ECParams.encPoint,DHM.bitsLE_eq_toBits,low, Nat.one_add,List.drop_succ_cons]

noncomputable def prepare (P : Certified.Params) (B : ℕ) :=
  route B [1,2,3] (tuple [field B 1,field B 2,writer P.val.curve.width 3])

theorem prepare_run (P : Certified.Params) (B : ℕ) (s u w : Word) (h : (encodeTuple [s,u,w]).length≤B) :
    (prepare P B).M.run (encodeTuple [s,u,w]) =
      PMF.pure (encodeTuple [s,u,P.val.curve.encPoint (BLSExtraction.readPoint P w)]) := by
  rw [prepare,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have hs := (field_len _ s (by simp : s∈[s,u,w])).trans h
  have hu := (field_len _ u (by simp : u∈[s,u,w])).trans h
  simp (config:={decide:=true}) [value_tuple,field,slice,point P,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hs,List.take_of_length_le hu]

noncomputable def evaluate (P : Certified.Params) (B : ℕ) := seq (prepare P B) (BLSFinalCurve.stage P)

theorem law (P : Certified.Params) (a r : Scalar P) (w : Word) (B : ℕ)
    (h : (BLSFinalCurve.input P r (P.val.g1 a.val) w).length≤B) :
    (evaluate P B).M.run (BLSFinalCurve.input P r (P.val.g1 a.val) w) =
      (CurveScalar.machine P.val.curve P.val.q.log2).M.run (BLSExtraction.extractInput P (BLSArithmetic.point P a.val) r w) := by
  unfold evaluate BLSFinalCurve.input
  rw [followed _ _ _ _ (prepare_run P B _ _ _ h)]
  exact BLSFinalCurve.arithmetic P r _ _ (CurvePoint.point_len ..) (CurvePoint.point_len ..)

theorem digits_bound (r : Fin 40) (off n : ℕ) : (digits r off n).bound ≤ 1+n*(off+n+10) := by
  induction n generalizing off with
  | zero => simp [digits,lit]
  | succ n ih =>
    have h := ih (off+1)
    simp only [digits,cat,digit,test,lit,List.length_cons,List.length_nil]
    nlinarith

end Foundations.BLSNormalize
