import Definitions.Def_Foundations_OneAssociatedAdmission
import Definitions.Def_Foundations_RejectionTape

/-! Costed decryption channel of the semantic-security observer. Validate the
whole pair and AD length, then perform replay detection on its exact wire word. -/
namespace Foundations.OneAssociatedDenial
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine RejectionAdmission OneAssociatedGame
open OneAssociatedAdmission (header header_law scan scan_law)
abbrev Word := List Bool
def pat (n d : ℕ) := header n (header d [])
theorem grammar (n d : ℕ) (q : Word) :
    acceptsPattern (pat n d) q=true ↔ ∃ c a : Word,c.length=n ∧ a.length=d ∧ q=encodeTuple [c,a] := by
  simp only [pat,header_law]
  constructor
  · rintro ⟨c,_,hc,rfl,a,tail,ha,rfl,h⟩
    have ht : tail=[] := by simpa [acceptsPattern] using h
    subst tail
    exact ⟨c,a,hc,ha,rfl⟩
  · rintro ⟨c,a,hc,ha,rfl⟩
    exact ⟨c,_,hc,rfl,a,[],ha,rfl,rfl⟩

noncomputable def casesFor (p : Params) (Q : ℕ) := (List.range (Q+1)).flatMap (fun n => (p.adLens.sort (·≤·)).map (pat n))
noncomputable def admitted (p : Params) (Q : ℕ) (q : Word) := (casesFor p Q).any fun p => acceptsPattern p q
theorem parse (p : Params) (Q : ℕ) (q : Word) (hq : q.length≤Q) :
    admitted p Q q=true ↔ ∃ c a,decodeArgs 2 q=some [c,a] ∧ a.length∈p.adLens := by
  simp only [admitted,casesFor,List.any_eq_true,List.mem_flatMap,List.mem_map,List.mem_range,Finset.mem_sort]
  constructor
  · rintro ⟨p,⟨n,hn,d,hd,rfl⟩,h⟩
    obtain ⟨c,a,_,ha,rfl⟩ := (grammar n d q).mp h
    exact ⟨c,a,EtM.decodeArgs_pair ..,ha ▸ hd⟩
  · rintro ⟨c,a,h,ha⟩
    have e := (EtM.decodeArgs_some h).2
    have hc : c.length<Q+1 := by rw [← e] at hq;simp [GGM.length_encodeTuple'] at hq;omega
    exact ⟨pat c.length a.length,⟨_,hc,_,ha,rfl⟩,(grammar ..).mpr ⟨_,_,rfl,rfl,e.symm⟩⟩

theorem result (p : Params) (Q : ℕ) (q : Word) (cs : List Word) (hq : q.length≤Q) :
    (if admitted p Q q then RejectionRouter.rejectWord cs q else [])=OneAssociatedSemantic.deny p q cs := by
  by_cases yes : admitted p Q q=true
  · obtain ⟨c,a,dec,ha⟩ := (parse p Q q hq).mp yes
    simp [yes,OneAssociatedSemantic.deny,dec,ha,RejectionRouter.rejectWord]
  · rw [if_neg yes]
    symm
    unfold OneAssociatedSemantic.deny
    split
    next c d h =>
      have hd : d.length∉p.adLens := fun hd => yes ((parse p Q q hq).mpr ⟨c,d,h,hd⟩)
      simp [hd]
    next => rfl

def clear : Prog 6 := .prim (.clear 3) ⨾ .prim (.clear 4)
noncomputable def program (p : Params) (Q W n : ℕ) : Prog 6 :=
  scan (casesFor p Q) ⨾ .ifBit 4 (clear ⨾ RejectionTape.program W n) clear
theorem shape (p : Params) (Q W n : ℕ) :
    (program p Q W n).LoopFree ∧ (program p Q W n).CoinFree := by
  obtain ⟨hl,hc⟩ := OneAssociatedAdmission.shape (casesFor p Q)
  exact ⟨⟨hl,⟨⟨trivial,trivial⟩,RejectionTape.loopFree ..⟩,trivial,trivial⟩,
    by simpa [program,clear,CoinFree,coinFreeB] using And.intro hc (RejectionTape.coinFree W n)⟩

noncomputable def count (p : Params) (Q W n : ℕ) :=
  22+( (casesFor p Q).map (fun pat => 6*pat.length+8)).sum+n*(8*W+8)
theorem size (p : Params) (Q W n : ℕ) : (program p Q W n).pcount ≤ count p Q W n := by
  have := OneAssociatedAdmission.weight (casesFor p Q)
  simp only [program,pcount,clear,count,RejectionTape.count]
  omega

theorem law (p : Params) (Q W n : ℕ) (q : Word) (cs : List Word) (hq : q.length≤Q)
    (hn : cs.length≤n) (hw : ∀ c∈cs,c.length<W) :
    (program p Q W n).run (Inline.layout (m:=3) q [] (encodeTuple cs))=
      Inline.layout q (OneAssociatedSemantic.deny p q cs) (encodeTuple cs) := by
  let s := Inline.layout (m:=3) q [] (encodeTuple cs)
  let z := (scan (casesFor p Q)).run s
  have H (i : Fin 6) (h₃ : i≠3) (h₄ : i≠4) : z i=s i :=
    run_eq_of_preserves _ (OneAssociatedAdmission.shape _).2 (OneAssociatedAdmission.preserves _ _ h₃ h₄) s
  have clean : clear.run z=s := by
    funext i
    fin_cases i <;> simp [clear,run_seq,run_prim,Prim.apply,Function.update_apply] <;> first | apply H _ (by decide) (by decide) | rfl
  have h := scan_law (casesFor p Q) s
  change z 4=if admitted p Q q then [true] else [] at h
  rw [← result p Q q cs hq]
  change (if hd (z 4) then (RejectionTape.program W n).run (clear.run z) else clear.run z) = _
  cases e : admitted p Q q <;> simp only [h,e,ite_true,ite_false,Bool.false_eq_true,hd,clean]
  · rfl
  · exact RejectionTape.law W n cs q hn hw

noncomputable def clock (p : Params) (Q W n B : ℕ) :=
  let c := count p Q W n
  c*(2*(B+c)+5)
noncomputable def routine (p : Params) (Q W n B : ℕ) : Relay.FwdRoutine 6 1 :=
  fwdF (liftOps (ops':=1) (XProg.prog (program p Q W n)).compile) (clock p Q W n B)

theorem realizes {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (p : Params)
    (Q W n B : ℕ) (q : Word) (cs : List Word) (hq : q.length≤Q) (hn : cs.length≤n)
    (hw : ∀ c∈cs,c.length<W) (hb : q.length≤B) (hl : (encodeTuple cs).length≤B) :
    Relay.FwdRuns O (routine p Q W n B) (Inline.layout (m:=3) q [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout q (OneAssociatedSemantic.deny p q cs) (encodeTuple cs),u)) := by
  let P := program p Q W n
  let s := Inline.layout (m:=3) q [] (encodeTuple cs)
  have fits : Fits s (fun _ => B) := by intro i;fin_cases i <;> simp_all [s,Inline.layout]
  have ht := timeBoundT_le_pcount P (shape ..).1 (fun _ => B) (fun _ => le_rfl)
  have b := size p Q W n
  have limit : XProg.timeBoundT (.prog P) (fun _ => B) ≤ clock p Q W n B :=
    ht.trans (Nat.mul_le_mul b (by dsimp [P];omega))
  have h := SRuns.lift (ops':=1) (srunsProg (.prog P) (ElGamalM.wf_of_lf _ (shape ..).1) (fun _ => B))
  have hh := h.mono limit (P':=fun x => x=s) (fun _ e => e ▸ fits)
  have H := fwdRuns_of_sruns O _ _ hh s rfl
  simpa [routine,s,P,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (shape p Q W n).2,
    law p Q W n q cs hq hn hw,ProbOracleComp.runWith_sample] using H
end Foundations.OneAssociatedDenial
