import Definitions.Def_Foundations_BLSAggregateRow

/-! # Joint native correction and multiplicity update for a loaded aggregate row -/
namespace Foundations.BLSAggregateCountRow
open SigabaNeo Cslib ROM Pairing BLSArithmetic BLSAggregateWire
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateRow (coeff wire)
abbrev W := List Bool
variable (P : Certified.Params)
def tokens (n : ℕ) : W := List.replicate n true
def packet (w : Wire P) (acc : W) (n : ℕ) :=
  encodeTuple [w.key,coeff P w.mask,coeff P w.popMask,w.proof,acc,[w.honest],[w.marked],tokens n]
def writer (B : ℕ) :=
  let keep := field B 8
  tuple [tuple [field B 1,field B 2,field B 3,field B 4,field B 5,field B 6,field B 7],
    test 6 0 (test 7 0 (cat (lit [true]) keep) keep) keep]
noncomputable def prepare (B : ℕ) := route B [1,2,3,4,5,6,7,8] (writer B)
theorem prepare_run (pop : Bool) (B : ℕ) (w : Wire P) (acc : W) (n : ℕ) (h : (packet P w acc n).length≤B) :
    (prepare B).M.run (packet P w acc n)=PMF.pure (encodeTuple [wire P pop w acc,
      tokens (n+(if BLSAggregateAdaptiveFold.select P w then 1 else 0))]) := by
  rw [packet] at h ⊢
  rw [prepare,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (arg : W) (e : arg ∈ [w.key,coeff P w.mask,coeff P w.popMask,w.proof,acc,[w.honest],[w.marked],tokens n]) :=
    (field_len _ arg e).trans h
  have hk := len w.key (by simp)
  have hr := len (coeff P w.mask) (by simp)
  have hj := len (coeff P w.popMask) (by simp)
  have hp := len w.proof (by simp)
  have ha := len acc (by simp)
  have he := len [w.honest] (by simp)
  have hm := len [w.marked] (by simp)
  have hn := len (tokens n) (by simp)
  have one : 1≤B := by simpa using he
  have countlen : n≤B := by simpa [tokens] using hn
  cases h₁ : w.honest <;> cases h₂ : w.marked <;>
    simp (config:={decide:=true}) [writer,wire,tokens,BLSAggregateAdaptiveFold.select,h₁,h₂,
      value_tuple,test,lit,cat,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
      List.take_of_length_le hk,List.take_of_length_le hr,List.take_of_length_le hj,
      List.take_of_length_le ha,List.take_of_length_le hp,List.take_of_length_le (by simpa using one : [true].length≤B),
      List.take_of_length_le (by simpa using one : [false].length≤B),countlen,Nat.min_eq_left, Nat.min_eq_right,
      List.replicate_succ]
noncomputable def machine (T : Transfer P) (pop : Bool) (B : ℕ) :=
  chain (prepare B) fun C => first C (BLSAggregateRow.machine P T pop C)
theorem run (T : Transfer P) (pop : Bool) (B : ℕ) (w : Wire P) (acc : W) (n : ℕ)
    (h : (packet P w acc n).length≤B) :
    (machine P T pop B).M.run (packet P w acc n)=(row P T pop w acc).map
      (fun y => encodeTuple [y,tokens (n+(if BLSAggregateAdaptiveFold.select P w then 1 else 0))]) := by
  apply pure_chain _ _ _ _ (prepare_run P pop B w acc n h)
  intro h₁
  rw [Cascade.PacketRoute.first_run _ _ _ _ h₁,BLSAggregateRow.run P T pop _ _ _ ((field_len _ _ (List.mem_cons_self ..)).trans h₁)]
end Foundations.BLSAggregateCountRow
