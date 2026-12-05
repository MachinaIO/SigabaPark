import Definitions.Def_Foundations_OneAssociatedSemantic
import Definitions.Def_Foundations_RejectionCPACost

/-! Theorem 9.5. A six-tape total admission handler for the semantic
observer: require three canonical frames, equal allowed message lengths,
an allowed AD length, and an unused single challenge slot. -/
namespace Foundations.OneAssociatedAdmission
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine RejectionAdmission OneAssociatedGame
abbrev Word := List Bool

def header (n : ℕ) (rest : Pattern) := cells n ++ some false :: rest
theorem header_law (n : ℕ) (rest : Pattern) (w : Word) :
    acceptsPattern (header n rest) w=true ↔ ∃ x y : Word, x.length=n ∧ w=MultiTapeTM.frame x ++ y ∧ acceptsPattern rest y=true := by
  rw [header,cells_spec]
  constructor
  · rintro ⟨x,tail,hl,rfl,h⟩
    cases tail with
    | nil => simp [acceptsPattern] at h
    | cons b bs =>
      cases b <;> simp [acceptsPattern] at h
      exact ⟨x,bs,hl,by simp [NumberKit.frame_eq,List.append_assoc],h⟩
  · rintro ⟨x,y,hl,rfl,h⟩
    exact ⟨x,false::y,hl,by simp [NumberKit.frame_eq,List.append_assoc],by simp [acceptsPattern,h]⟩

def pattern (n d : ℕ) := header n (header n (header d []))
theorem grammar (n d : ℕ) (w : Word) :
    acceptsPattern (pattern n d) w=true ↔ ∃ l r a : Word,
    l.length=n ∧ r.length=n ∧ a.length=d ∧ w=encodeTuple [l,r,a] := by
  simp only [pattern,header_law]
  constructor
  · rintro ⟨l,_,hl,rfl,r,_,hr,rfl,a,tail,ha,rfl,h⟩
    have ht : tail=[] := by simpa [acceptsPattern] using h
    subst tail
    exact ⟨l,r,a,hl,hr,ha,by simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc]⟩
  · rintro ⟨l,r,a,hl,hr,ha,rfl⟩
    exact ⟨l,_,hl,rfl,r,_,hr,rfl,a,[],ha,rfl,rfl⟩

noncomputable def casesFor (p : Params) :=
  (p.cipher.msgLens.sort (·≤·)).flatMap (fun n => (p.adLens.sort (·≤·)).map (pattern n))
noncomputable def valid (p : Params) (q : Word) := (casesFor p).any fun pat => acceptsPattern pat q

theorem parsed (p : Params) (q : Word) (cs : List Word) :
    (cs.isEmpty && valid p q) = (OneAssociatedSemantic.parse p q cs).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.isEmpty_iff,valid,casesFor,List.any_eq_true,List.mem_flatMap,
    List.mem_map,Finset.mem_sort]
  constructor
  · rintro ⟨he,pat,⟨n,hn,d,hd,rfl⟩,h⟩
    obtain ⟨l,r,a,hl,hr,ha,rfl⟩ := (grammar n d q).mp h
    have dec : decodeArgs 3 (encodeTuple [l,r,a])=some [l,r,a] := CPACipher.decodeArgs_encodeTuple [l,r,a]
    simp [OneAssociatedSemantic.parse,dec,he,Cipher.IsMsg,HasLen,hl,hr,ha,hn,hd]
  · intro H
    cases h : OneAssociatedSemantic.parse p q cs with
    | none => simp [h] at H
    | some z =>
      obtain ⟨l,r,a⟩ := z
      obtain ⟨he,hl,hr,len,hd⟩ := OneAssociatedSemantic.parsed p h
      have eq : encodeTuple [l,r,a]=q := by
        unfold OneAssociatedSemantic.parse at h
        split at h
        next l' r' a' dec =>
          split at h <;> simp_all
          exact (EtM.decodeArgs_some dec).2
        next => contradiction
      exact ⟨he,pattern l.length a.length,⟨l.length,hl,a.length,hd,rfl⟩,
        (grammar ..).mpr ⟨l,r,a,rfl,len.symm,rfl,eq.symm⟩⟩

def scan : List Pattern → Prog 6
  | [] => .prim (.clear 4)
  | pat::ps => .prim (.copy 3 0) ⨾ test pat ⨾ .ifBit 4 (Prog.nop 4) (scan ps)
theorem shape (ps : List Pattern) : (scan ps).LoopFree ∧ (scan ps).CoinFree := by
  induction ps with
  | nil => exact ⟨trivial,rfl⟩
  | cons pat ps ih =>
    exact ⟨⟨trivial,test_lf _,trivial,ih.1⟩,by simpa [scan,CoinFree,coinFreeB,Prog.nop] using And.intro (test_cf pat) ih.2⟩

theorem preserves (ps : List Pattern) (i : Fin 6) (h₃ : i≠3) (h₄ : i≠4) : (scan ps).Preserves i := by
  induction ps with
  | nil => simp [scan,Preserves,Prim.writes,h₄]
  | cons pat ps ih => simp [scan,Preserves,Prim.writes,h₃,h₄,test_pres pat i h₃ h₄,Prog.nop,ih]

theorem scan_law (ps : List Pattern) (s : Store 6) :
    (scan ps).run s 4=if ps.any (fun pat => acceptsPattern pat (s 0)) then [true] else [] := by
  induction ps generalizing s with
  | nil => simp [scan,run_prim,Prim.apply]
  | cons pat ps ih =>
    let v := (Prim.copy 3 0).apply s
    let z := (test pat).run v
    have h0 : z 0=s 0 := (run_eq_of_preserves _ (test_cf _) (test_pres _ _ (by decide) (by decide)) v).trans (by simp [v,Prim.apply])
    have h4 : z 4=if acceptsPattern pat (s 0) then [true] else [] := by simpa [z,v,Prim.apply] using test_result pat v
    change (if hd (z 4) then (Prog.nop 4).run z else (scan ps).run z) 4=_
    cases h : acceptsPattern pat (s 0) <;> simp [h4,h,hd,run_nop,ih,h0]

noncomputable def program (p : Params) : Prog 6 :=
  .ifBlank 2 (scan (casesFor p) ⨾ .prim (.copy 1 4) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)) (Prog.nop 1)

theorem weight (ps : List Pattern) :
    (scan ps).pcount≤1+(ps.map (fun pat => 6*pat.length+8)).sum := by
  induction ps with
  | nil => decide
  | cons pat ps ih =>
    have := RejectionCPA.test_count pat
    simp [scan,pcount,Prog.nop] at *;omega

def count (ps : List Pattern) := 7+(ps.map (fun pat => 6*pat.length+8)).sum
theorem resources (p : Params) : (program p).LoopFree ∧ (program p).CoinFree ∧ (program p).pcount≤count (casesFor p) := by
  have ⟨hl,hc⟩ := shape (casesFor p)
  refine ⟨⟨⟨hl,trivial,trivial,trivial⟩,trivial⟩,?_,?_⟩
  · simpa [program,CoinFree,coinFreeB,Prog.nop] using hc
  · have := weight (casesFor p);simp only [program,pcount,count,Prog.nop];omega

theorem run (p : Params) (q : Word) (cs : List Word) :
    (program p).run (Inline.layout (m:=3) q [] (encodeTuple cs)) =
      Inline.layout q (if (OneAssociatedSemantic.parse p q cs).isSome then [true] else []) (encodeTuple cs) := by
  rw [← parsed]
  cases cs with
  | nil =>
    let s := Inline.layout (m:=3) q [] []
    let z := (scan (casesFor p)).run s
    have H (i : Fin 6) (h₃ : i≠3) (h₄ : i≠4) : z i=s i := run_eq_of_preserves _ (shape _).2 (preserves _ _ h₃ h₄) s
    have ans := scan_law (casesFor p) s
    change z 4=if valid p q then [true] else [] at ans
    simp only [program,run_ifBlank,Prog.encodeTuple_nil,show Inline.layout (m:=3) q [] [] 2=[] by rfl,
      ite_true,run_seq,run_prim,List.isEmpty_nil,Bool.true_and]
    have h0 := H 0 (by decide) (by decide)
    have h2 := H 2 (by decide) (by decide)
    have h5 := H 5 (by decide) (by decide)
    funext i;fin_cases i <;> simp [Prim.apply,← show (scan (casesFor p)).run s=z from rfl,s,Inline.layout] at * <;> first | assumption | rfl
  | cons c cs =>
    have ne : encodeTuple (c::cs)≠[] := by cases c <;> simp [Prog.encodeTuple_cons,MultiTapeTM.frame]
    simp [program,run_ifBlank,Inline.layout,ne,run_nop]

end Foundations.OneAssociatedAdmission
