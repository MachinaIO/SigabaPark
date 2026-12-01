import Definitions.Def_Foundations_OneAssociatedHostLaw
import Definitions.Def_Foundations_OneAssociatedTotalCandidate
import Definitions.Def_Foundations_OneAssociatedDenial

/-! Parse the raw host request and retain the private replay word in the
same tape views used by the physical encrypt-and-forward routine. -/
namespace Foundations.OneAssociatedHostGate
open Cslib Turing SigabaNeo Tape Tape.Prog EtMR EtMM HashSignS SchnorrIDR LamportCanonU
open OneAssociatedGame (W Params)
theorem fits (p : Pattern) (w : W) : FitsWord p w ↔ RejectionAdmission.acceptsPattern p w=true := by
  induction p generalizing w with
  | nil => simp [FitsWord,RejectionAdmission.acceptsPattern]
  | cons a p ih => cases w with
    | nil => simp [FitsWord,RejectionAdmission.acceptsPattern]
    | cons b w => cases a with
      | none => simp [FitsWord,RejectionAdmission.acceptsPattern,ih]
      | some a => cases a <;> cases b <;> simp [FitsWord,RejectionAdmission.acceptsPattern,ih]
theorem other (p : Pattern) (s : Store 42) (i : Fin 42) (hi : i≠30) (ho : i≠41) : (test p).run s i=s i := by
  induction p generalizing s with
  | nil => by_cases h : s 30=[] <;> simp [test,run_ifBlank,h,acceptP,failP,run_putW,run_prim,Prim.apply,ho]
  | cons a p ih =>
    cases a with
    | none => by_cases h : s 30=[] <;> simp [test,run_ifBlank,h,failP,run_seq,ih,run_prim,Prim.apply,hi,ho]
    | some a => cases a <;> by_cases h : s 30=[] <;> by_cases g : hd (s 30)=true <;>
        simp [test,run_ifBlank,run_ifBit,h,g,failP,run_seq,ih,run_prim,Prim.apply,hi,ho]
def scan : List Pattern → Prog 42
  | [] => .prim (.clear 41)
  | p::ps => .prim (.copy 30 39) ⨾ test p ⨾ .ifBit 41 (Prog.nop 41) (scan ps)
theorem law (ps : List Pattern) (s : Store 42) :
    ((scan ps).run s 41=EtMM.flagW (ps.any (fun p => RejectionAdmission.acceptsPattern p (s 39)))) ∧
    ∀ i : Fin 42,i≠30 → i≠41 → (scan ps).run s i=s i := by
  induction ps generalizing s with
  | nil => simp [scan,run_prim,Prim.apply,EtMM.flagW];intros;simp_all
  | cons p ps ih =>
    let z := (test p).run ((Prim.copy (30:Fin 42) 39).apply s)
    have keep (i : Fin 42) (a : i≠30) (b : i≠41) : z i=s i := (other _ _ i a b).trans (by simp [Prim.apply,a])
    have seen := test_correct p ((Prim.copy (30:Fin 42) 39).apply s)
    change (z 41=[true] ↔ FitsWord p (s 39)) ∧ (z 41=[] ↔ ¬FitsWord p (s 39)) at seen
    change ((if hd (z 41) then (Prog.nop 41).run z else (scan ps).run z) 41=_) ∧ _
    by_cases h : FitsWord p (s 39)
    · have v := (fits ..).mp h
      simp only [scan,run_seq,run_ifBit,show (test p).run ((prim (Prim.copy (30:Fin 42) 39)).run s)=z from rfl,
        seen.1.mpr h,hd,List.headD_cons,ite_true,run_nop,List.any_cons,v,Bool.true_or]
      exact ⟨rfl,keep⟩
    · have v : RejectionAdmission.acceptsPattern p (s 39)=false := Bool.eq_false_iff.mpr (fun e => h ((fits ..).mpr e))
      simp only [scan,run_seq,run_ifBit,show (test p).run ((prim (Prim.copy (30:Fin 42) 39)).run s)=z from rfl,
        seen.2.mpr h,hd,List.headD_nil,Bool.false_eq_true,ite_false,run_nop,List.any_cons,v,Bool.false_or]
      exact ⟨(ih z).1.trans (by rw [keep 39 (by decide) (by decide)]), fun i a b => ((ih z).2 i a b).trans (keep i a b)⟩
theorem shape (ps : List Pattern) : (scan ps).LoopFree ∧ (scan ps).CoinFree := by
  induction ps with
  | nil => exact ⟨trivial,rfl⟩
  | cons p ps ih => exact ⟨⟨trivial,lf_test p,trivial,ih.1⟩,by simpa [scan,CoinFree,coinFreeB,Prog.nop] using And.intro (cf_test p) ih.2⟩
noncomputable def first (p : Params) : Prog 42 :=
  .ifBlank 2 (scan (OneAssociatedAdmission.casesFor p) ⨾ .prim (.copy 28 41)) (.prim (.clear 28)) ⨾
    .prim (.copy 40 39) ⨾ keepP [2,28,40]
def before (ok : Bool) (q st : W) : Store 42 := Function.update (Function.update (lv [] st) 28 (EtMM.flagW ok)) 40 q
theorem beforeLaw (p : Params) (T : ℕ) (q : W) (rs : List W) (hq : q.length≤T) :
    (first p).run (v0 T q (encodeTuple rs))=before (OneAssociatedSemantic.parse p q rs).isSome q (encodeTuple rs) := by
  rw [← OneAssociatedAdmission.parsed]
  let s := v0 T q (encodeTuple rs)
  have sq : s 39=q := List.take_of_length_le (by omega)
  have st : s 2=encodeTuple rs := rfl
  have zz := law (OneAssociatedAdmission.casesFor p) s
  rw [sq] at zz
  have emp : encodeTuple rs=[] ↔ rs=[] := by cases rs with
    | nil => simp [encodeTuple_nil]
    | cons r rs => cases r <;> simp [encodeTuple_cons,MultiTapeTM.frame]
  change (first p).run s=_
  simp only [first,run_seq,run_prim,run_ifBlank,st,emp]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> by_cases e : rs=[] <;>
      simp [e,Prim.apply,before,lv,zz.1,zz.2 2 (by decide) (by decide),zz.2 39 (by decide) (by decide),sq,st,
        OneAssociatedAdmission.valid,EtMM.flagW,List.isEmpty_iff,run_seq,run_prim]
  · intro i hi;simp [before,lv,Function.update_apply] at *;grind
end Foundations.OneAssociatedHostGate
