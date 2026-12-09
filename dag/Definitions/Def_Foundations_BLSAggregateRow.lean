import Definitions.Def_Foundations_BLSAggregateAdaptiveFold
import Definitions.Def_Foundations_BLSAggregateSetup

/-! # Native correction for a single aggregate BLS row -/
namespace Foundations.BLSAggregateRow
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSAggregateWire
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (state view)
abbrev W := List Bool
variable (P : Certified.Params)
local instance prime : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
def coeff (r : F P) := AdditivePad.word P.val.q r.val
def bits (r : F P) := toBits (P.val.q.log2+1) r.val
def wire (pop : Bool) (w : Wire P) (acc : W) :=
  encodeTuple [w.key,coeff P w.mask,coeff P w.popMask,w.proof,acc,[w.honest],[w.marked]]

def adjusted (active : Bool) (r j : F P) := r-(if active then j else 0)
theorem subtraction (r j : F P) :
    (AdditivePad.machine P.val.q true).run (coeff P j++coeff P r) = PMF.pure (coeff P (r-j)) := by
  let q := P.val.q
  have prime := (Params.primes_of_check P.property.1).2
  have h := AdditivePad.run_machine q prime.pos true j.val r.val (ZMod.val_lt _) (ZMod.val_lt _)
  have hv : DLog.ECParams.subm q r.val j.val = (r-j).val := by
    have hz := congrArg ZMod.val (CurveModel.cast_sub q r.val j.val prime.pos)
    have lt : DLog.ECParams.subm q r.val j.val<q := Nat.mod_lt _ prime.pos
    simpa only [ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.mod_eq_of_lt lt] using hz
  simpa only [coeff,AdditivePad.multiplier,ite_true,CurveField.minus_value q _ _ prime.one_lt (ZMod.val_lt _) (ZMod.val_lt _),hv] using h

def chooseW (P : Certified.Params) (pop : Bool) (B : ℕ) :=
  let active := fun (yes no : Writer) => if pop then test 6 0 no (test 7 0 yes no) else no
  tuple [cat (active (field B 3) (lit (coeff P 0))) (field B 2),field B 1,field B 4,field B 5,active (lit [true]) (lit [])]
noncomputable def choose (P : Certified.Params) (pop : Bool) (B : ℕ) := route B [1,2,3,4,5,6,7] (chooseW P pop B)
def flag (b : Bool) : W := if b then [true] else []

theorem choose_run (pop honest marked : Bool) (B : ℕ) (base proof acc : W) (r j : F P)
    (h : (encodeTuple [base,coeff P r,coeff P j,proof,acc,[honest],[marked]]).length≤B) :
    (choose P pop B).M.run (encodeTuple [base,coeff P r,coeff P j,proof,acc,[honest],[marked]]) =
    PMF.pure (encodeTuple [coeff P (if pop && !honest && marked then j else 0)++coeff P r,base,proof,acc,flag (pop && !honest && marked)]) := by
  rw [choose,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[base,coeff P r,coeff P j,proof,acc,[honest],[marked]]) := (field_len _ x hx).trans h
  have hb := len base (by simp)
  have hr := len (coeff P r) (by simp)
  have hj := len (coeff P j) (by simp)
  have hp := len proof (by simp)
  have ha := len acc (by simp)
  cases pop <;> cases honest <;> cases marked <;>
    simp (config:={decide:=true}) [chooseW,flag,test,lit,cat,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le hb,List.take_of_length_le hr,List.take_of_length_le hj,List.take_of_length_le hp,List.take_of_length_le ha]

def firstW (P : Certified.Params) (B : ℕ) := tuple [tuple [slice 1 0 (P.val.q.log2+1), BLSNormalize.writer P.val.curve.width 2,BLSNormalize.writer P.val.curve.width 4],field B 3,field B 5]
noncomputable def firstArgs (P : Certified.Params) (B : ℕ) := route B [1,2,3,4,5] (firstW P B)

theorem first_run (B : ℕ) (r : F P) (base proof acc f : W) (h : (encodeTuple [coeff P r,base,proof,acc,f]).length≤B) :
    (firstArgs P B).M.run (encodeTuple [coeff P r,base,proof,acc,f]) =
      PMF.pure (encodeTuple [BLSAggregateUnmask.registers P r.val base acc,proof,f]) := by
  rw [firstArgs,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have hp := (field_len _ proof (by simp)).trans h
  have hf := (field_len _ f (by simp)).trans h
  have hq := (Params.primes_of_check P.property.1).2.ne_zero
  have hw := Nat.lt_size.mpr (Nat.log2_self_le hq)
  simp (config:={decide:=true}) [firstW,value_tuple,field,slice,BLSNormalize.point,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,coeff,AdditivePad.word,
    ModArith.take_toBits _ _ _ (by unfold AdditivePad.width;omega : P.val.q.log2+1≤AdditivePad.width P.val.q),
    BLSAggregateUnmask.registers,CurveRound.registers,List.take_of_length_le hp,List.take_of_length_le hf]

def lastW (P : Certified.Params) (B : ℕ) := tuple [field B 3,field B 1,tuple [lit (bits P 1),BLSNormalize.writer P.val.curve.width 2,BLSNormalize.writer P.val.curve.width 1]]
noncomputable def lastArgs (P : Certified.Params) (B : ℕ) := route B [1,2,3] (lastW P B)
theorem last_run (B : ℕ) (y proof f : W) (h : (encodeTuple [y,proof,f]).length≤B) :
    (lastArgs P B).M.run (encodeTuple [y,proof,f]) =
      PMF.pure (encodeTuple [f,y,BLSAggregateUnmask.registers P (1 : F P).val proof y]) := by
  rw [lastArgs,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have hy := (field_len _ y (by simp)).trans h
  have hf := (field_len _ f (by simp)).trans h
  simp (config:={decide:=true}) [lastW,lit,value_tuple,field,slice,BLSNormalize.point,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,bits,
    BLSAggregateUnmask.registers,CurveRound.registers,List.take_of_length_le hy,List.take_of_length_le hf]
noncomputable def last (B : ℕ) := chain (lastArgs P B) fun C =>
  BLSAdmission.stage BLSFuelMachine.nonempty C (BLSAggregateRecover.scalar P)
noncomputable def first (B : ℕ) := carry (firstArgs P B) (fun _ => BLSAggregateRecover.scalar P) (last P)
noncomputable def operation (pop : Bool) (B : ℕ) := carry (choose P pop B)
  (fun _ => BLSVerifyMachine.evaluator (AdditivePad.machine P.val.q true)) (first P)
noncomputable def machine (T : Transfer P) (pop : Bool) (B : ℕ) :=
  chain (ShamirRoot.first B (BLSVerifyMachine.evaluator T.machine)) (operation P pop)

theorem first_law (B : ℕ) (r : F P) (base proof acc : W) (b : Bool) (h : (encodeTuple [coeff P r,base,proof,acc,flag b]).length≤B) :
    (first P B).M.run (encodeTuple [coeff P r,base,proof,acc,flag b]) =
      (linearCall P r base acc).bind (fun y => if b then linearCall P 1 proof y else PMF.pure y) := by
  apply carry_run _ _ _ _ _ _ (first_run P _ _ _ _ _ _ h) _ id
  · intro _;rw [PMF.map_id];rfl
  · intro y _ h₁
    apply pure_chain _ _ _ _ (last_run P _ _ _ _ h₁)
    intro h₂
    rw [BLSAdmission.law _ _ _ _ _ _ h₂]
    cases b <;> simp [flag,linearCall,BLSAggregateRecover.scalar]

theorem run (T : Transfer P) (pop : Bool) (B : ℕ) (w : Wire P) (acc : W) (h : (wire P pop w acc).length≤B) :
    (machine P T pop B).M.run (wire P pop w acc) = row P T pop w acc := by
  let b := pop && !w.honest && w.marked
  let enc (y : W) := encodeTuple [y,coeff P w.mask,coeff P w.popMask,w.proof,acc,[w.honest],[w.marked]]
  apply map_chain _ _ _ (T.machine.run w.key) enc
  · exact Cascade.PacketRoute.first_run B (BLSVerifyMachine.evaluator T.machine) _ _ h
  · intro base _ h₁
    apply pure_carry _ _ _ _ _ (coeff P (adjusted P b w.mask w.popMask)) _ (choose_run P pop w.honest w.marked _ _ _ _ _ _ h₁)
    · intro _;exact subtraction P _ _
    · intro h₂
      apply (first_law P _ _ _ _ _ b h₂).trans
      by_cases hb : b=true
      · simp [adjusted,hb,b] at *
      · have e : b=false := Bool.eq_false_iff.mpr hb
        simp [adjusted,e,show (pop && !w.honest && w.marked)=false from e,PMF.bind_pure] 
end Foundations.BLSAggregateRow
