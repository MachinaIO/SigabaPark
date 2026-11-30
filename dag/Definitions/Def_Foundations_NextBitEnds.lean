import Definitions.Def_Foundations_NextBitHandler

/-! Input and output adapters of the adaptive next-bit reduction. The last bit
of the fixed-width oracle state is the target. A singleton answer leaves
exactly one symbol after dropping the state contribution to the pair length. -/
namespace Foundations.NextBitHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing

def preP (p : PRG.Params) : Prog 5 :=
  NumberKit.dropN 0 (ModuloChallenge.prefixLen p) ⨾ DHM.unframeN 1 0 p.outLen ⨾
    .prim (.snocHead 1 1) ⨾ .prim (.cons 1 false)
noncomputable def pre (p : PRG.Params) :=
  (preP p).toMachine 0 1 (ModuloChallenge.inputLen p)

theorem preFlags (p : PRG.Params) : (preP p).LoopFree ∧ (preP p).CoinFree := by
  refine ⟨⟨DHM.lf_dropN ..,DHM.lf_unframeN ..,trivial,trivial⟩,?_⟩
  have h := NumberKit.coinFree_dropN (k := 5) 0 (ModuloChallenge.prefixLen p)
  have g := DHM.cf_unframeN (k := 5) 1 0 p.outLen
  simp only [preP,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨h,g,trivial,trivial⟩

theorem pre_law (p : PRG.Params) (w : List Bool) (hw : w.length=p.outLen) (hl : 0<p.outLen) :
    (pre p).run (PRG.challengeWord p w) = PMF.pure (fresh w) := by
  have e : (PRG.challengeWord p w).length ≤ ModuloChallenge.inputLen p := by
    simp [ModuloChallenge.inputLen,ModuloChallenge.prefixLen,PRG.challengeWord,encodeTuple_cons,
      encodeTuple_nil,length_frame,hw]; omega
  rw [pre,run_toMachine _ (ElGamalM.wf_of_lf _ (preFlags p).1) _ _ _ _ e,
    law_eq_run_of_coinFree _ (preFlags p).2,PMF.pure_map]
  simp only [preP,run_seq,NumberKit.run_dropN,← hw]
  rw [DHM.run_unframeN (by decide : (1 : Fin 5) ≠ 0) w [] _ (by
    simp [inputStore,PRG.challengeWord,encodeTuple_cons,encodeTuple_nil,ModuloChallenge.prefixLen])]
  cases w with
  | nil => simp_all
  | cons b bs => simp [run_prim,Prim.apply,inputStore,fresh]

def lastP : ℕ → Prog 8
  | 0 => nop 2
  | n+1 => .ifBlank 0 (nop 2) (.prim (.pop 0 2) ⨾ lastP n)

theorem last_law (n : ℕ) (s : Store 8) (w : List Bool) (b : Bool) (hs : s 0=w++[b])
    (hn : w.length+1 ≤ n) : run (lastP n) s = Function.update (Function.update s 0 []) 2 [b] := by
  induction n generalizing s w with
  | zero => omega
  | succ n ih =>
    rw [lastP,run_ifBlank,if_neg (by simp [hs]),run_seq,run_prim]
    cases w with
    | nil =>
      have rest : ∀ (j : ℕ) (s' : Store 8), s' 0=[] → run (lastP j) s'=s' := by
        rintro (_|j) s' hz
        · simp [lastP]
        · simp [lastP,run_ifBlank,hz]
      rw [rest _ _ (by simp [Prim.apply,hs])]
      simp [Prim.apply,hs]
    | cons d ds =>
      rw [ih _ ds (by simp [Prim.apply,hs]) (by simp at hn;omega)]
      funext j; by_cases h : j=2 <;> by_cases h' : j=0 <;> simp [Prim.apply,Function.update_apply,h,h']

def postP (L n : ℕ) : Prog 8 :=
  .prim (.snocHead 3 0) ⨾ .prim (.copy 1 0) ⨾ NumberKit.dropN 1 (2*(L+2)+2) ⨾
  lastP n ⨾ .prim (.eq 1 2 4) ⨾
  .ifBit 3 (.prim (.copy 5 4)) (putW 5 [false]) ⨾ .prim (.eq 5 2 7)

noncomputable def post (L n : ℕ) := (postP L n).toMachine 0 7 n

theorem lastFlags (n : ℕ) : (lastP n).LoopFree ∧ (lastP n).CoinFree ∧ (lastP n).pcount=3*n+1 := by
  induction n with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ n ih =>
    refine ⟨⟨trivial,trivial,ih.1⟩,?_,?_⟩
    · simpa [lastP,nop,CoinFree,coinFreeB] using ih.2.1
    · simp [lastP,pcount,nop,ih.2.2]; omega
theorem postFlags (L n : ℕ) : (postP L n).LoopFree ∧ (postP L n).CoinFree := by
  refine ⟨⟨trivial,trivial,DHM.lf_dropN ..,(lastFlags n).1,trivial,⟨trivial,loopFree_putW ..⟩,trivial⟩,?_⟩
  have h := NumberKit.coinFree_dropN (k := 8) 1 (2*(L+2)+2)
  have g := (lastFlags n).2.1
  simp only [postP,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨trivial,trivial,h,g,trivial,⟨trivial,rfl⟩,trivial⟩

theorem post_law (L n : ℕ) (o u : List Bool) (b : Bool) (hu : u.length+1=L+2)
    (hn : (pairOut o (u++[b])).length ≤ n) :
    (post L n).run (pairOut o (u++[b])) = PMF.pure [decide ((o=[true]) = (b=true))] := by
  let x := pairOut o (u++[b])
  let tail := o++[false,true]++dbl u++[b]
  have hx : x=tail++[b] := by simp [x,tail,pairOut,dbl,List.append_assoc]
  have hlen : x.length = o.length+(2*(L+2)+2) := by
    simp [x,pairOut,dbl,List.length_flatMap,Function.comp_def]; omega
  have hlast : tail.length+1 ≤ n := by change x.length ≤ n at hn; simpa [hx] using hn
  have head : x.headD false = o.headD false := by cases o <;> rfl
  have check : (x.drop (2*(L+2)+2) = [b]) ↔ o.length=1 := by
    constructor
    · intro e; have := congrArg List.length e; simp [hlen] at this; omega
    · intro e
      have d : 2*(L+2)+2=tail.length := by have := congrArg List.length hx; simp [hlen,e] at this; omega
      simp [hx,d]
  have bcond : (o.headD false=true ∧ o.length=1) ↔ o=[true] := by
    cases o with
    | nil => simp
    | cons a w => cases w <;> simp
  rw [post,run_toMachine _ (ElGamalM.wf_of_lf _ (postFlags L n).1) _ _ _ _ hn,
    law_eq_run_of_coinFree _ (postFlags L n).2,PMF.pure_map]
  change PMF.pure (run (postP L n) (inputStore 0 x) 7) = _
  simp only [postP,run_seq,run_prim,NumberKit.run_dropN]
  rw [last_law n _ tail b (by simp [Prim.apply,inputStore,hx]) hlast,run_ifBit]
  simp only [Prim.apply,run_putW,run_prim]
  have hh : hd (x.take 1) = o.headD false := by
    rw [←head]; cases x <;> rfl
  by_cases ho : o=[true]
  · obtain ⟨h₁,h₂⟩ := bcond.mpr ho
    have hpos := hh.trans h₁
    cases b <;> simp [inputStore,hpos,check,h₂,ho]
  · by_cases h₁ : o.headD false=true
    · have h₂ : o.length ≠ 1 := fun e => ho (bcond.mp ⟨h₁,e⟩)
      have hpos := hh.trans h₁
      cases b <;> simp [inputStore,hpos,check,h₂,ho]
    · have hneg : hd (x.take 1) ≠ true := fun e => h₁ (hh.symm.trans e)
      cases b <;> simp [inputStore,hneg,ho]
end Foundations.NextBitHandler
