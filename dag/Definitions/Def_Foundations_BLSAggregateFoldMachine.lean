import Definitions.Def_Foundations_BLSAggregateTableSpace
import Definitions.Def_Foundations_BLSAggregateRound
import Definitions.Def_Foundations_BLSAggregateRepeat
import Definitions.Def_Foundations_BLSAggregateFoldSpace
import Definitions.Def_Foundations_BLSAggregateParsedRows
/-! # One shared-table tape machine for the entire adaptive aggregate fold -/
namespace Foundations.BLSAggregateFoldMachine
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateParsedRows (Raw Good)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
local instance : BEq (Idx P I) := instBEqOfDecidableEq
abbrev State := BLSAggregateAdaptiveFold.State (I:=I) P
abbrev Cursor := List (Raw P I) × State (I:=I) P
def raw (f : Raw P I → Word) (rs : List (Raw P I)) := encodeTuple (rs.map f)
def enc (pk : Key P) (sig : Word) (x : Cursor (I:=I) P) :=
  BLSAggregateRound.enc P code pk (x.1.map Raw.kw) (x.1.map Raw.mw) sig x.2
noncomputable def next (pop : Bool) (Q t : ℕ) (pk : Key P) (T : Transfer P) (x : Cursor (I:=I) P) : PMF (Cursor (I:=I) P) :=
  match x.1 with
  | [] => PMF.pure x
  | r::rs => (BLSAggregateAdaptiveFold.step P (BLSBoundedReduction.entries P Q t) pop pk T r.row x.2).map (Prod.mk rs)
noncomputable def U := (CurveScalar.machine P.val.curve P.val.q.log2).bound + BLSSingleCapacity.n P
noncomputable def cap (L N V M : ℕ) := 2*(3*V+BLSSingleCapacity.k P+U P+M+
  N*(2*BLSRecognizedLookup.entryBound P (BLSAggregateIndex.width P L)+1))+7
def Valid (pop : Bool) (N V M : ℕ) (j : ℕ) (x : Cursor (I:=I) P) :=
  x.1.length≤j ∧ (∀ r∈x.1,Good P code pop r) ∧ (raw P Raw.kw x.1).length≤V ∧
    (raw P Raw.mw x.1).length≤V ∧ x.2.1.length+3*j≤N ∧ x.2.2.2+j≤M ∧ x.2.2.1.length≤U P
theorem fit (pop : Bool) (L N V M j : ℕ) (pk : Key P) (sig : Word) (x : Cursor (I:=I) P)
    (len : ∀ i,(code i).length≤L) (hs : sig.length≤V) (h : Valid P code pop N V M j x) :
    (enc P code pk sig x).length≤cap P L N V M := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := h
  have tab := BLSAggregateTableSpace.table P code L N x.2.1 len (by omega)
  have key := BLSAggregateIndex.key_len P pk
  unfold enc BLSAggregateRound.enc BLSAggregateRound.layout cap
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,
    BLSAggregateCountRow.tokens,List.length_replicate]
  unfold raw at h₁ h₂
  unfold BLSSingleCapacity.k;omega
theorem tail (f : Raw P I→Word) (r : Raw P I) (rs : List (Raw P I)) :
    (raw P f rs).length≤(raw P f (r::rs)).length := by
  simp [raw,encodeTuple_cons]
theorem stable (pop : Bool) (Q t N V M j : ℕ) (pk : Key P) (T : Transfer P) (x y : Cursor (I:=I) P)
    (hx : Valid P code pop N V M (j+1) x) (hy : y∈(next P pop Q t pk T x).support) :
    Valid P code pop N V M j y := by
  obtain ⟨rs,z⟩ := x
  obtain ⟨hr,hg,hk,hm,ht,hn,ha⟩ := hx
  cases rs with
  | nil =>
    simp only [next,PMF.mem_support_pure_iff] at hy
    subst y
    exact ⟨Nat.zero_le _,hg,hk,hm,by dsimp only at *;omega,by dsimp only at *;omega,ha⟩
  | cons r rs =>
    obtain ⟨s,hs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have H := BLSAggregateFoldSpace.step P T pop Q t pk r.row z s hs
    simp only [List.length_cons] at hr
    exact ⟨by dsimp only at *;simp_all only [List.length_cons,Nat.add_le_add_iff_right],
      fun _ h => hg _ (List.mem_cons_of_mem _ h),(tail P _ _ _).trans hk,(tail P _ _ _).trans hm,
      by dsimp only at *;omega,by dsimp only at *;omega,H.2.2.trans (Nat.le_add_right ..)⟩
noncomputable def machine (K : Subgroup P) (R : Message code) (T : Transfer P) (pop : Bool) (Q t L N V M : ℕ) :=
  let B := cap P L N V M
  BLSAggregateRepeat.machine (BLSAggregateRound.machine P code K R T pop Q t L N B).M B M
theorem iter (pop : Bool) (Q t j : ℕ) (pk : Key P) (T : Transfer P) (rs : List (Raw P I)) (z : State (I:=I) P)
    (h : rs.length≤j) :
    BLSAggregateRepeat.rounds (next P pop Q t pk T) j (rs,z)=
      (BLSAggregateAdaptiveFold.fold P (BLSBoundedReduction.entries P Q t) pop pk T (rs.map Raw.row) z).map
        (Prod.mk ([] : List (Raw P I))) := by
  induction j generalizing rs z with
  | zero =>
    have eq : rs=[] := List.length_eq_zero_iff.mp (by omega)
    subst rs;simp [BLSAggregateRepeat.rounds,BLSAggregateAdaptiveFold.fold]
  | succ j ih =>
    cases rs with
    | nil => simpa only [BLSAggregateRepeat.rounds,next,PMF.pure_bind] using ih [] z (Nat.zero_le _)
    | cons r rs =>
      simp only [BLSAggregateRepeat.rounds,next,PMF.bind_map,BLSAggregateAdaptiveFold.fold,List.map_cons,
        List.foldlM_cons,Probability.PMF.monad_bind_eq_bind,PMF.map_bind]
      apply congrArg _;funext s
      exact ih rs s (by simpa using h)
theorem run (K : Subgroup P) (R : Message code) (T : Transfer P) (pop : Bool) (Q t L N V M : ℕ)
    (pk : Key P) (sig : Word) (rs : List (Raw P I)) (z : State (I:=I) P) (len : ∀ i,(code i).length≤L)
    (hs : sig.length≤V) (h : Valid P code pop N V M M (rs,z)) :
    (machine P code K R T pop Q t L N V M).run (BLSAggregateRepeat.wrap (enc P code pk sig (rs,z))) =
      (BLSAggregateAdaptiveFold.fold P (BLSBoundedReduction.entries P Q t) pop pk T (rs.map Raw.row) z).map
        (fun s => BLSAggregateRepeat.wrap (enc P code pk sig ([],s))) := by
  let B := cap P L N V M
  have localLaw (j : ℕ) (x : Cursor (I:=I) P) (hx : Valid P code pop N V M (j+1) x) :
      (BLSAggregateRound.machine P code K R T pop Q t L N B).M.run (enc P code pk sig x) =
        (next P pop Q t pk T x).map (enc P code pk sig) := by
    have fit := fit P code pop L N V M _ pk sig x len hs hx
    rcases x with ⟨_|⟨r,rs⟩,s⟩
    · rw [next,PMF.pure_map]
      exact BLSAggregateRound.idle P code K R T pop Q t L N _ pk sig s fit
    · obtain ⟨_,good,_,_,ht,_,_⟩ := hx
      have step := BLSAggregateRound.run P code K R T pop Q t L N B pk r.row.1.1 r.row.1.2 r.row.2 sig r.kw r.mw
        (rs.map Raw.kw) (rs.map Raw.mw) s len (by dsimp only at ht;omega) (good _ List.mem_cons_self) fit
      rcases r with ⟨kw,mw,⟨⟨k,i⟩,proof⟩⟩
      simpa only [next,PMF.map_comp,Function.comp_def,enc,List.map_cons] using step
  rw [machine,BLSAggregateRepeat.law _ B M (enc P code pk sig) (next P pop Q t pk T)
    (Valid P code pop N V M) (fun j x hx => fit P code pop L N V M j pk sig x len hs hx) localLaw
    (fun j x hx y hy => stable P code pop Q t N V M j pk T x y hx hy) (rs,z) h,iter P pop Q t M pk T rs z h.1,PMF.map_comp]
  rfl
end Foundations.BLSAggregateFoldMachine
