import Definitions.Def_Foundations_ThresholdElGamalInterpolationTape
import Definitions.Def_Foundations_ThresholdRSAUnitTape
import Definitions.Def_Foundations_ThresholdFeldmanSharing
import Definitions.Def_Foundations_CurveAnswer

/-! Feldman share verification (§22.4). The input contains the modulus, base,
candidate scalar and all coefficient commitments. The tape computes both
sides and returns their equality bit. -/
namespace Foundations.ThresholdFeldmanTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashWires RSAHashStages ThresholdElGamalInterpolationTape
variable {p q k : ℕ} [NeZero p] [Fact q.Prime]

def expectedBound (w b k : ℕ) := 100000000000000000000000000*(k*w+(2*w+3+(k*(2*w+b+5)+1))+10)^5

noncomputable def expectedStage (w b p k : ℕ) (x : ZMod q) : Stage :=
  let f := fun j : Fin k => x^j.val
  let es := powers b k f
  ⟨ThresholdPowerProductTape.machine w p es,expectedBound w b k,by
    have h (m : ℕ) (v : Fin m → ZMod q) : ThresholdPowerProductTape.count w (powers b m v)=m*(2*w+b+5)+1 := by
      induction m with
      | zero => simp [powers,ThresholdPowerProductTape.count]
      | succ m ih =>
        simp only [powers,List.ofFn_succ,ThresholdPowerProductTape.count,length_toBits]
        change _+ThresholdPowerProductTape.count w (powers b m (fun j => v j.succ))=_
        rw [ih];ring
    have hc := ThresholdPowerProductTape.cost w p es
    have hl : es.length=k := List.length_ofFn
    rw [hl,ThresholdPowerProductTape.work,show ThresholdPowerProductTape.count w es=_ from h k f] at hc
    exact hc⟩

def widths (w b k : ℕ) := [w,w,b,k*w]
def powerArg (w : ℕ) :=
  Expr.cat (.framed (.cat (.reg 2) (.reg 1))) (tuple [.literal [false],.reg 2,.reg 1,.literal (toBits w 1),.reg 3])
noncomputable def positive (w b : ℕ) : Stage :=
  ShamirRoot.seq ⟨AccumulatorSignedPower.machine w b,AccumulatorSignedPower.bound w b,AccumulatorSignedPower.cost ..⟩ (unbox w)

noncomputable def verifier (w b p k : ℕ) (x : ZMod q) : Stage :=
  let ks := widths w b k
  ShamirRoot.seq (save ks (.reg 3) (expectedStage w b p k x)) (ShamirRoot.seq (save (w::ks) (powerArg w) (positive w b))
    (ShamirRoot.seq (route (w::w::ks) (tuple [.reg 0,.reg 1])) (CurveAnswer.eqStage w)))

noncomputable def budget (w b k : ℕ) :=
  let ks := widths w b k
  let arg := Expr.cat (.framed (.reg 3)) .input
  let first := 500000*(route ks arg).bound*(Carry.onFirstFactor (width (bytes ks) ks arg)*expectedBound w b k)
  500000*first*(500000*(save (w::ks) (powerArg w) (positive w b)).bound*
    (500000*(route (w::w::ks) (tuple [.reg 0,.reg 1])).bound*(CurveAnswer.eqStage w).bound))

theorem cost (w b p k : ℕ) (x : ZMod q) : (verifier w b p k x).M.cost≤budget w b k :=
  (verifier w b p k x).cost

def input (w b : ℕ) (g : (ZMod p)ˣ) (y : ZMod q) (C : Fin k → (ZMod p)ˣ) :=
  encodeTuple [toBits w p,ThresholdRSAUnitTape.word w g,toBits b y.val,ThresholdPowerProductTape.words w (bases k C)]

theorem law {w b : ℕ} (hp : 1<p) (hw : 2*p≤2^w) (hb : q≤2^b) (g : (ZMod p)ˣ) (x y : ZMod q)
    (C : Fin k → (ZMod p)ˣ) : (verifier w b p k x).M.run (input w b g y C) =
      PMF.pure [decide (ThresholdElGamalFull.power g y = ThresholdFeldmanSharing.expected C x)] := by
  let G := ThresholdRSAUnitTape.word w g
  let vs := ThresholdPowerProductTape.words w (bases k C)
  let ws := [toBits w p,G,toBits b y.val,vs]
  let target := ThresholdFeldmanSharing.expected C x
  let lhs := ThresholdElGamalFull.power g y
  let W := ThresholdRSAUnitTape.word (n := p) w
  have vl : vs.length=k*w := by simp [vs,bases,ThresholdPowerProductTape.words,List.length_flatten,List.map_ofFn,Function.comp_def]
  have hs : ws.map List.length=widths w b k := by simp [ws,G,ThresholdRSAUnitTape.word,widths,vl]
  let f := fun j : Fin k => x^j.val
  have ht := ThresholdPowerProductTape.law hp hw (powers b k f) (bases k C) (by simp [powers,bases])
  rw [product_ofFn hb] at ht
  have hpre := save_run (widths w b k) (.reg 3) (expectedStage w b p k x) ws (W target) hs ht
  have tlen : (W target).length=w := length_toBits .. 
  have llen : (W lhs).length=w := length_toBits ..
  have hs' : (W target::ws).map List.length=w::widths w b k := by simp [tlen,hs]
  have hh := ThresholdRSAUnitTape.signed w b (show p<2^w by omega) hp g 1 (y.val : ℤ) (show (Int.ofNat y.val).natAbs<2^b from y.val_lt.trans_le hb)
  have hi : eval id (encodeTuple (W target::ws)) (W target::ws) (powerArg w) =
      AccumulatorSignedPower.input w b p ((1:(ZMod p)ˣ):ZMod p).val (g:ZMod p).val y.val false := by
    simp [powerArg,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,ws,G,ThresholdRSAUnitTape.word,
      eval,frame_id,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  have hl : (positive w b).M.run (eval id (encodeTuple (W target::ws)) (W target::ws) (powerArg w)) = PMF.pure (W lhs) := by
    rw [hi,positive]
    simp only [Int.natAbs_natCast,Int.natCast_nonneg,decide_false,zpow_natCast,one_mul] at hh
    rw [followed _ _ _ _ hh]
    exact AccumulatorBinding.unbox_run ..
  have hpow := save_run _ _ _ _ _ hs' hl
  have hs'' : (W lhs::W target::ws).map List.length=w::w::widths w b k := by simp [llen,hs']
  have hr := route_run _ (tuple [.reg 0,.reg 1]) _ hs''
  change (verifier w b p k x).M.run (encodeTuple ws)=_
  rw [verifier,followed _ _ _ _ hpre,followed _ _ _ _ hpow,followed _ _ _ _ hr]
  change (CurveAnswer.eqStage w).M.run (encodeTuple [W lhs,W target])=_
  rw [CurveAnswer.compare w _ _ llen tlen]
  have hon (a : (ZMod p)ˣ) : val (W a)=(a:ZMod p).val :=
    ModArith.toBits_lt_val ((ZMod.val_lt _).trans (show p<2^w by omega))
  have hiff : W lhs=W target ↔ lhs=target := by
    refine ⟨fun h => ?_,congrArg W⟩
    apply Units.ext
    apply ZMod.val_injective
    simpa only [hon] using congrArg val h
  simp only [hiff];rfl

end Foundations.ThresholdFeldmanTape
