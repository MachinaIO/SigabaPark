import Definitions.Def_Foundations_RSAFDHIntervalCheck
import Definitions.Def_Foundations_FDHVerifyPost
import Definitions.Def_Foundations_SigmaOrClosedChoice
/-! # Validation of bounded native interval verification packets
Every field needed by modular exponentiation is checked before the fixed-width
arithmetic stage receives the runtime modulus, signature, and digest. -/
namespace Foundations.RSAFDHIntervalPacket
open SigabaNeo Cslib ROM IDHostCircuit MerkleBounds
structure Size where
  T : ℕ
  L : ℕ
  w : ℕ
  m : ℕ
def span (a : Size) := a.T+a.L+a.w+a.m+2*(a.T+a.w+1)+2
def cap (a : Size) := 2*(a.T+a.w+1)+2
def input : Input Size span where
  D a := {s : Word // s.length≤cap a}
  word _ x := x.val
  cap := cap
  fits _ x := x.property
  poly := linear (by intro a;dsimp [span,cap];omega)
noncomputable def test (u : Wire input) (n : Size → ℕ) (h : Poly span n) : Wire input :=
  u.feed (fun a => ⟨BonehBoyen.DomainPorts.test {n a},_,BonehBoyen.DomainPorts.cost _⟩)
    (fun a x => FDHRuntimePhase.bit (decide ((u.value a x).length=n a)))
    (by intro a x;simpa [HasLen,BLSRecognition.answer,FDHRuntimePhase.bit] using BonehBoyen.DomainPorts.law {n a} (u.value a x)) (by
      simp [BonehBoyen.DomainPorts.list]
      repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def checked (u : Wire input) (n : Size → ℕ) (h : Poly span n) (ok : Wire input) : Wire input :=
  IDMarkedDispatch.choose (test u n h) (literal input [true]) ok (literal input (encodeTuple [[false]]))
noncomputable def gate :=
  let x := root input
  let y := x.atField 0
  let v := x.atField 1
  let pk := v.atField 1
  let msg := v.atField 2
  let sg := v.atField 3
  let yes := tupleW [literal input [true],pk,sg,y]
  let hL : Poly span Size.L := linear (by intro;dsimp [span];omega)
  checked v Size.T (linear (by intro;dsimp [span];omega))
    (checked msg Size.m (linear (by intro;dsimp [span];omega))
      (checked pk Size.L hL (checked sg Size.L hL (checked y Size.w (linear (by intro;dsimp [span];omega)) yes))))
def valid (a : Size) (v y : Word) : Prop :=
  v.length=a.T ∧ (nth 2 v).length=a.m ∧ (nth 1 v).length=a.L ∧ (nth 3 v).length=a.L ∧ y.length=a.w
instance (a : Size) (v y : Word) : Decidable (valid a v y) := by unfold valid;infer_instance
def yes (v y : Word) := encodeTuple [[true],nth 1 v,nth 3 v,y]
def no := encodeTuple [[false]]
theorem law (a : Size) (v y : Word) (size : (encodeTuple [y,v]).length ≤ cap a) :
    (gate.gate a).M.run (encodeTuple [y,v])=PMF.pure (if valid a v y then yes v y else no) := by
  let x : input.D a := ⟨_,size⟩
  apply (gate.run a x).trans
  have select (u k : Wire input) (n h) : (checked u n h k).value a x =
      (if (u.value a x).length=n a then k.value a x else no) := by
    change (if FDHRuntimePhase.bit _=[true] then _ else _)=_
    by_cases hh : (u.value a x).length=n a <;> simp [hh,FDHRuntimePhase.bit,literal,no]
  simp only [gate,select,tuple_value,List.map_cons,List.map_nil,value_at]
  simp [root,input,x,nth_tuple,List.getD,valid,yes,no,literal,ite_and]
end Foundations.RSAFDHIntervalPacket

namespace Foundations.RSAFDHIntervalPacket
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM IDHostCircuit ShamirRoot RSAHashStages RSAHashWires
noncomputable def reject := route [1] (.literal no)
noncomputable def post (a : Size) (e : ℕ) :=
  seq (gate.gate a) (SigmaOrClosedChoice.choose 1 (bytes (RSAFDHIntervalCheck.ks a.L a.w)) 3
    (RSAFDHIntervalCheck.machine a.L a.w e).M reject.M)
def accept (a : Size) (e n : ℕ) (v y : Word) :=
  decide (valid a v y ∧ val (nth 3 v)<n ∧ val (nth 3 v)^e%n=val y+1)
theorem run (a : Size) (e n : ℕ) (v y : Word) (fit : (encodeTuple [y,v]).length≤cap a)
    (key : valid a v y → nth 1 v=toBits a.L n) (hw : n<2^a.L) (hb : 2^a.w<n) :
    (post a e).M.run (encodeTuple [y,v])=PMF.pure (encodeTuple [[accept a e n v y]]) := by
  rw [post,followed _ _ _ _ (law a v y fit)]
  by_cases ok : valid a v y
  · rw [if_pos ok]
    have hwrd : (nth 3 v).length=a.L := ok.2.2.2.1
    have hy := ok.2.2.2.2
    have num := val_lt (nth 3 v)
    rw [hwrd] at num
    have canon : nth 3 v=toBits a.L (val (nth 3 v)) := by rw [←hwrd,toBits_val]
    have len : (yes v y).length=bytes (RSAFDHIntervalCheck.ks a.L a.w) := by
      rw [yes,enc_len]
      simp [RSAFDHIntervalCheck.ks,hwrd,hy,key ok]
    rw [SigmaOrClosedChoice.run 1 (bytes (RSAFDHIntervalCheck.ks a.L a.w)) 3 (RSAFDHIntervalCheck.machine a.L a.w e).M reject.M _ true len (by rfl)]
    change (RSAFDHIntervalCheck.machine a.L a.w e).M.run (yes v y)=_
    have one : 1<n := by have := Nat.one_le_two_pow (n:=a.w);omega
    simpa only [yes,←key ok,←canon,accept,ok,true_and] using
      RSAFDHIntervalCheck.checkRun a.L a.w n e (val (nth 3 v)) y hw one num hy hb
  · rw [if_neg ok,SigmaOrClosedChoice.run _ _ _ _ _ _ false (by rfl) (by rfl)]
    simpa [reject,no,eval,accept,ok] using route_run [1] (.literal no) [[false]] (by decide)
end Foundations.RSAFDHIntervalPacket
