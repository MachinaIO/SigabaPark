import Definitions.Def_Foundations_BLSAggregateInverse
import Definitions.Def_Foundations_BLSNativeCost

/-! # Native aggregate unmasking using the multiplicity and correction on tape -/
namespace Foundations.BLSAggregateRecover
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM Pairing BLSGroupROM
open Cascade.PacketChain Cascade.PacketRoute ShamirRoot Yao.PrepWriter
abbrev W := List Bool
variable (P : Certified.Params)
local instance prime : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
def width := P.val.q.log2+1
def bits (x : ℕ) := toBits (width P) x
def canon (w : W) := P.val.curve.encPoint (BLSExtraction.readPoint P w)

def openCountW (B : ℕ) := tuple [tuple [field B 1],field B 2,field B 3]
noncomputable def openCount (B : ℕ) := route B [1,2,3] (openCountW B)

theorem openCount_run (B : ℕ) (d sig corr : W) (h : (encodeTuple [d,sig,corr]).length≤B) :
    (openCount B).M.run (encodeTuple [d,sig,corr]) = PMF.pure (encodeTuple [encodeTuple [d],sig,corr]) := by
  rw [openCount,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[d,sig,corr]) := (field_len _ x hx).trans h
  have hd := len d (by simp)
  have hsig := len sig (by simp)
  have hcorr := len corr (by simp)
  simp (config:={decide:=true}) [openCountW,lit,value_tuple,field,slice,BLSNormalize.point,canon,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hd,List.take_of_length_le hsig,List.take_of_length_le hcorr]

def subtractW (P : Certified.Params) (B : ℕ) := tuple [tuple [lit (bits P (P.val.q-1)),BLSNormalize.writer P.val.curve.width 3,BLSNormalize.writer P.val.curve.width 2],field B 1]
noncomputable def subtract (P : Certified.Params) (B : ℕ) := route B [1,2,3] (subtractW P B)

theorem subtract_run (B : ℕ) (inv sig corr : W) (h : (encodeTuple [inv,sig,corr]).length≤B) :
    (subtract P B).M.run (encodeTuple [inv,sig,corr]) = PMF.pure (encodeTuple [encodeTuple [bits P (P.val.q-1),canon P corr,canon P sig],inv]) := by
  rw [subtract,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[inv,sig,corr]) := (field_len _ x hx).trans h
  have hinv := len inv (by simp)
  have hsig := len sig (by simp)
  have hcorr := len corr (by simp)
  simp (config:={decide:=true}) [subtractW,lit,value_tuple,field,slice,BLSNormalize.point,canon,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hinv,List.take_of_length_le hsig,List.take_of_length_le hcorr]

def scaleW (P : Certified.Params) (B : ℕ) := tuple [field B 2,BLSNormalize.writer P.val.curve.width 1,lit (canon P (P.val.g1 0))]
noncomputable def scale (P : Certified.Params) (B : ℕ) := route B [1,2] (scaleW P B)

theorem scale_run (B : ℕ) (diff inv : W) (h : (encodeTuple [diff,inv]).length≤B) :
    (scale P B).M.run (encodeTuple [diff,inv]) = PMF.pure (encodeTuple [inv,canon P diff,canon P (P.val.g1 0)]) := by
  rw [scale,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[diff,inv]) := (field_len _ x hx).trans h
  have hdiff := len diff (by simp)
  have hinv := len inv (by simp)
  simp (config:={decide:=true}) [scaleW,lit,value_tuple,field,slice,BLSNormalize.point,canon,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hdiff,List.take_of_length_le hinv]

noncomputable def scalar := CurveScalar.machine P.val.curve P.val.q.log2
noncomputable def scaled (B : ℕ) := seq (scale P B) (scalar P)
noncomputable def unmask (B : ℕ) := carry (subtract P B) (fun _ => scalar P) (scaled P)
noncomputable def machine (B : ℕ) := carry (openCount B) (fun _ => BLSAggregateInverse.machine (width P) P.val.q)
  (fun C => chain (BLSPrivateLookup.unpack C) (unmask P))

theorem run (B d : ℕ) (sig corr : W) (hd : d<P.val.q)
    (h : (encodeTuple [bits P d,sig,corr]).length≤B) :
    (machine P B).M.run (encodeTuple [bits P d,sig,corr]) = BLSAggregateUnmask.recover P d sig corr := by
  let inv := ((d : ZMod P.val.q)⁻¹).val
  apply pure_carry _ _ _ _ _ (encodeTuple [bits P inv]) _ (openCount_run B _ _ _ h)
    (fun _ => BLSAggregateInverse.run _ _ _ (Params.primes_of_check P.property.1).2 Nat.lt_log2_self hd)
  intro h₁
  apply pure_chain _ _ _ _ ((BLSPrivateLookup.unpack_run _ _ _ _ h₁).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple ..)))
  intro h₂
  unfold BLSAggregateUnmask.recover
  apply carry_run _ _ _ _ _ _ (subtract_run P _ _ _ _ h₂) _ id
  · intro _
    rw [PMF.map_id]
    rfl
  · intro x _ h₃
    exact followed _ _ _ _ (scale_run P _ x _ h₃)

open BLSAggregateWire BLSAggregateExtraction in
theorem accepted (B : ℕ) (pop : Bool) (rs : List (Row P.val.q)) (a b : ZMod P.val.q)
    (ok : ∀ r∈rs,Valid a b pop r) (marked : ∃ r∈rs,selected r=true) (small : rs.length<P.val.q)
    (fit : (encodeTuple [bits P (rs.filter selected).length,group P (rs.map (term b pop)).sum,
      group P (rs.map (known pop)).sum]).length≤B) :
    (machine P B).M.run (encodeTuple [bits P (rs.filter selected).length,group P (rs.map (term b pop)).sum,
      group P (rs.map (known pop)).sum]) = PMF.pure (group P (a*b)) := by
  obtain ⟨r,hr,hm⟩ := marked
  have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨hr,hm⟩)
  have lt := (List.length_filter_le selected rs).trans_lt small
  rw [run P B _ _ _ lt fit]
  simpa only [group,ZMod.val_mul] using BLSAggregateUnmask.recovered P (rs.filter selected).length
    (rs.map (term b pop)).sum.val (rs.map (known pop)).sum.val a.val b.val pos lt
    (by simpa using BLSAggregateExtraction.split_sum a b pop rs ok)

end Foundations.BLSAggregateRecover
