import Definitions.Def_Foundations_LamportMap

/-! # A fixed-width framing test for canonical signature forgeries -/
namespace Foundations.LamportCanonU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport

abbrev Pattern := List (Option Bool)

def FitsWord : Pattern → List Bool → Prop
  | [], w => w=[]
  | _::_, [] => False
  | a::as,b::bs => (a=none ∨ a=some b) ∧ FitsWord as bs

theorem match_append (a b : Pattern) (w : List Bool) : FitsWord (a++b) w ↔
    ∃ u v,w=u++v ∧ FitsWord a u ∧ FitsWord b v := by
  induction a generalizing w with
  | nil => simp [FitsWord]
  | cons x a ih =>
    cases w with
    | nil =>
      constructor
      · simp [FitsWord]
      · rintro ⟨u,v,h,hu,_⟩
        cases u <;> simp_all [FitsWord]
    | cons z zs =>
      constructor
      · rintro ⟨hz,hm⟩
        obtain ⟨u,v,rfl,hu,hv⟩ := (ih zs).mp hm
        exact ⟨z::u,v,rfl,⟨hz,hu⟩,hv⟩
      · rintro ⟨_ | ⟨c,u⟩,v,h,hu,hv⟩
        · exact False.elim hu
        · simp only [List.cons_append,List.cons.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨hu.1,(ih _).mpr ⟨u,v,rfl,hu.2,hv⟩⟩

def framePat : Pattern → Pattern
  | [] => [some false]
  | x::xs => some true :: x :: framePat xs

theorem match_frame (p : Pattern) (w : List Bool) : FitsWord (framePat p) w ↔
    ∃ u,w=MultiTapeTM.frame u ∧ FitsWord p u := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => simp [framePat,FitsWord,MultiTapeTM.frame_nil]
    | cons a w => simp [framePat,FitsWord,MultiTapeTM.frame_nil]
  | cons x p ih =>
    constructor
    · intro h
      cases w with
      | nil => exact False.elim h
      | cons b w =>
        obtain ⟨h₁,h₂⟩ := h
        have hb : b=true := by simpa [eq_comm] using h₁
        subst b
        cases w with
        | nil => exact False.elim h₂
        | cons c w =>
          obtain ⟨hc,h₃⟩ := h₂
          obtain ⟨u,rfl,hu⟩ := (ih w).mp h₃
          exact ⟨c::u,by simp [MultiTapeTM.frame_cons],⟨hc,hu⟩⟩
    · rintro ⟨_ | ⟨c,u⟩,rfl,h⟩
      · exact False.elim h
      · rw [MultiTapeTM.frame_cons]
        exact ⟨Or.inr rfl,h.1,(ih _).mpr ⟨u,rfl,h.2⟩⟩

def fields (p : Pattern) : ℕ → Pattern
  | 0 => []
  | k+1 => framePat p ++ fields p k

theorem match_fields (p : Pattern) (k : ℕ) (w : List Bool) : FitsWord (fields p k) w ↔
    ∃ xs,w=encodeTuple xs ∧ xs.length=k ∧ ∀ x∈xs,FitsWord p x := by
  induction k generalizing w with
  | zero => simp [fields,FitsWord,encodeTuple_nil]
  | succ k ih =>
    rw [fields,match_append]
    constructor
    · rintro ⟨u,v,rfl,hu,hv⟩
      obtain ⟨x,rfl,hx⟩ := (match_frame ..).mp hu
      obtain ⟨xs,rfl,hl,hw⟩ := (ih _).mp hv
      exact ⟨x::xs,(encodeTuple_cons ..).symm,by simp [hl],by simpa using And.intro hx hw⟩
    · rintro ⟨_ | ⟨x,xs⟩,rfl,hl,hw⟩
      · simp at hl
      · exact ⟨_,_,encodeTuple_cons ..,(match_frame ..).mpr ⟨x,rfl,hw x (by simp)⟩,
          (ih _).mpr ⟨xs,rfl,by simpa using hl,fun z hz => hw z (by simp [hz])⟩⟩

theorem wild (n : ℕ) (w : List Bool) : FitsWord (List.replicate n none) w ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [FitsWord]
  | succ n ih => cases w <;> simp [List.replicate_succ,FitsWord,ih]

def schema (p : Params) := framePat (List.replicate p.msgLen none) ++
  framePat (fields (List.replicate p.len none) p.msgLen)

theorem match_schema (p : Params) (o : List Bool) : FitsWord (schema p) o ↔ Canon p o := by
  rw [schema,match_append]
  constructor
  · rintro ⟨u,v,rfl,hu,hv⟩
    obtain ⟨m,rfl,hm⟩ := (match_frame ..).mp hu
    obtain ⟨z,rfl,hz⟩ := (match_frame ..).mp hv
    obtain ⟨ss,rfl,hl,hs⟩ := (match_fields ..).mp hz
    exact ⟨m,ss,by simp [encodeTuple_cons,encodeTuple_nil],(wild ..).mp hm,hl,
      fun x hx => (wild ..).mp (hs x hx)⟩
  · rintro ⟨m,ss,rfl,hm,hl,hs⟩
    exact ⟨_,_,by simp [encodeTuple_cons,encodeTuple_nil],(match_frame ..).mpr ⟨m,rfl,(wild ..).mpr hm⟩,
      (match_frame ..).mpr ⟨_,rfl,(match_fields ..).mpr ⟨ss,rfl,hl,fun x hx => (wild ..).mpr (hs x hx)⟩⟩⟩

def failP : Prog 42 := .prim (.clear 41)
def acceptP : Prog 42 := putW 41 [true]

def test : Pattern → Prog 42
  | [] => .ifBlank 30 acceptP failP
  | a::p =>
    let next := .prim (.tail 30) ⨾ test p
    .ifBlank 30 failP (match a with
      | none => next
      | some true => .ifBit 30 next failP
      | some false => .ifBit 30 failP next)

theorem test_correct (p : Pattern) (s : Store 42) :
    (run (test p) s 41 = [true] ↔ FitsWord p (s 30)) ∧
    (run (test p) s 41 = [] ↔ ¬ FitsWord p (s 30)) := by
  induction p generalizing s with
  | nil =>
    cases h : s 30 <;>
      simp [test,run_ifBlank,h,FitsWord,acceptP,failP,run_putW,run_prim,Prim.apply]
  | cons a p ih =>
    have h := ih (Function.update s 30 (s 30).tail)
    cases hw : s 30 with
    | nil => simp [test,hw,run_ifBlank,failP,FitsWord,run_prim,Prim.apply]
    | cons b bs =>
      cases a with
      | none => simpa [test,hw,run_ifBlank,run_seq,run_prim,Prim.apply,FitsWord] using h
      | some a =>
        cases a <;> cases b <;>
          simp_all [test,hw,run_ifBlank,run_ifBit,hd,run_seq,run_prim,Prim.apply,failP,FitsWord]

theorem lf_test (p : Pattern) : (test p).LoopFree := by
  induction p with
  | nil => exact ⟨loopFree_putW ..,trivial⟩
  | cons a p ih => cases a with
    | none => exact ⟨trivial,trivial,ih⟩
    | some b => cases b <;> simp [test,failP,LoopFree,ih]

theorem cf_test (p : Pattern) : (test p).CoinFree := by
  induction p with
  | nil =>
    have h := coinFree_putW (41 : Fin 42) [true]
    simpa [test,failP,acceptP,CoinFree,coinFreeB] using h
  | cons a p ih =>
    cases a with
    | none => simpa [test,failP,CoinFree,coinFreeB] using ih
    | some b => cases b <;> simpa [test,failP,CoinFree,coinFreeB] using ih

theorem count_test (p : Pattern) : pcount (test p) ≤ 5*p.length+4 := by
  induction p with
  | nil => decide
  | cons a p ih =>
    cases a with
    | none => simp [test,failP,pcount]; omega
    | some b => cases b <;> simp [test,failP,pcount] <;> omega

theorem frame_length (p : Pattern) : (framePat p).length=2*p.length+1 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [framePat,ih];omega

theorem fields_length (p : Pattern) (k : ℕ) : (fields p k).length=k*(2*p.length+1) := by
  induction k with
  | zero => simp [fields]
  | succ k ih => simp [fields,frame_length,ih];ring

theorem schema_length (p : Params) : (schema p).length=canonLen p := by
  simp [schema,frame_length,fields_length,canonLen]

theorem test_schema (p : Params) (s : Store 42) :
    (run (test (schema p)) s 41 = [true] ↔ Canon p (s 30)) ∧
    (run (test (schema p)) s 41 = [] ↔ ¬ Canon p (s 30)) := by
  simpa only [match_schema] using test_correct (schema p) s

end Foundations.LamportCanonU
