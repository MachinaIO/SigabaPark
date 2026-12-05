import Definitions.Def_Foundations_NextBitForward
import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder

/-! Boneh–Shoup §3.7.2. Reconstruct all Goldreich–Levin candidates from
the raw predictor replies. Each reply is reused for every candidate guess.
A countdown computes strict majority and the output contains the candidates
in the decoder's order, including repeated candidates. -/
namespace Foundations.SubsetSumBallots
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Cslib.BitString Cslib.Crypto.GoldreichLevin

def tally : List Bool → Prog 4
  | [] => nop 0
  | c::cs =>
    .ifBit 0 (if c then nop 2 else .prim (.tail 2)) (if c then .prim (.tail 2) else nop 2) ⨾
    .prim (.tail 0) ⨾ tally cs

def corrected (v c : List Bool) := v.zipWith Bool.xor c

theorem tally_run (c v rest : List Bool) (h : v.length=c.length) (s : Store 4) (hs : s 0=v++rest) :
    run (tally c) s =
      Function.update (Function.update s 0 rest) 2 ((s 2).drop ((corrected v c).filter id).length) := by
  induction c generalizing v s with
  | nil =>
    have : v=[] := List.length_eq_zero_iff.mp h
    subst v
    simp [tally,corrected] at hs ⊢
    simp [←hs]
  | cons b bs ih =>
    cases v with
    | nil => simp at h
    | cons a as =>
      have h' : as.length=bs.length := by simpa using h
      cases a <;> cases b <;>
        simp only [tally,run_seq,run_ifBit,hs,List.cons_append,hd,List.headD_cons,Bool.false_eq_true,
          ite_false,ite_true,run_nop,run_prim,Prim.apply] <;>
        rw [ih as h' _ (by simp [hs])] <;>
        funext j <;> by_cases h₀ : j=0 <;> by_cases h₂ : j=2 <;>
        simp [hs,h₀,h₂,corrected,Function.update_apply,←List.drop_one,List.drop_drop,Nat.add_comm]

def row (c : List Bool) : Prog 4 :=
  putW 2 (List.replicate (c.length/2+1) true) ⨾ tally c ⨾
    .ifBlank 2 (.prim (.snoc 1 true)) (.prim (.snoc 1 false))

theorem row_run (c v rest : List Bool) (h : v.length=c.length) (s : Store 4) (hs : s 0=v++rest) :
    let z := run (row c) s
    z 0=rest ∧ z 1=s 1++[listStrictMajority (corrected v c)] ∧ z 3=s 3 := by
  simp only [row,run_seq,run_putW]
  rw [tally_run _ v rest h _ (by simp [hs]),run_ifBlank]
  have len : (corrected v c).length=c.length := by simp [corrected,h]
  have eq : (List.replicate (c.length/2+1) true).drop ((corrected v c).filter id).length=[] ↔
      (corrected v c).length < 2*((corrected v c).filter id).length := by simp [len]; omega
  simp only [Function.update_self]
  split <;> rename_i he <;> simp [run_prim,Prim.apply,listStrictMajority,←eq,he] at * <;> omega

def rows (c : List Bool) : ℕ → Prog 4
  | 0 => nop 0
  | n+1 => row c ⨾ rows c n

theorem rows_run (c : List Bool) (vs : List (List Bool)) (hv : ∀ v∈vs, v.length=c.length)
    (s : Store 4) (hs : s 0=vs.flatten) :
    let z := run (rows c vs.length) s
    z 1=s 1++vs.map (fun v => listStrictMajority (corrected v c)) ∧ z 3=s 3 := by
  induction vs generalizing s with
  | nil => simp [rows]
  | cons v vs ih =>
    have ⟨e0,e1,e3⟩ := row_run c v vs.flatten (hv v (by simp)) s (by simpa using hs)
    obtain ⟨h1,h3⟩ := ih (fun x hx => hv x (by simp [hx])) _ e0
    simpa [rows,run_seq,e1,e3,List.append_assoc] using And.intro h1 h3

def guesses (n : ℕ) : List (List Bool) → Prog 4
  | [] => nop 1
  | c::cs => .prim (.copy 0 3) ⨾ rows c n ⨾ guesses n cs

theorem guesses_run (cs vs : List (List Bool)) (hv : ∀ c∈cs, ∀ v∈vs, v.length=c.length)
    (s : Store 4) (hs : s 3=vs.flatten) :
    run (guesses vs.length cs) s 1 = s 1 ++ cs.flatMap (fun c => vs.map (fun v => listStrictMajority (corrected v c))) := by
  induction cs generalizing s with
  | nil => simp [guesses]
  | cons c cs ih =>
    simp only [guesses,run_seq,run_prim,Prim.apply]
    obtain ⟨e1,e3⟩ := rows_run c vs (hv c (by simp)) (Function.update s 0 (s 3)) (by simp [hs])
    rw [ih (fun x hx => hv x (by simp [hx])) _ (by simpa [hs] using e3),e1]
    simp [List.append_assoc]

def corrections (k : ℕ) := (enumList k).map (fun g => (nonzeroSelectors k).map (listDot g))
noncomputable def machine (n k : ℕ) := (guesses n (corrections k)).toMachine 3 1 (n*(nonzeroSelectors k).length)

theorem tally_flags (c : List Bool) : (tally c).LoopFree ∧ (tally c).CoinFree ∧ (tally c).pcount=4*c.length+1 := by
  induction c with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons b bs ih =>
    cases b <;> refine ⟨⟨⟨trivial,trivial⟩,trivial,ih.1⟩,?_,?_⟩ <;>
      first | simpa [tally,nop,CoinFree,coinFreeB] using ih.2.1 | simp [tally,pcount,nop,ih.2.2]; omega

theorem row_flags (c : List Bool) : (row c).LoopFree ∧ (row c).CoinFree ∧ (row c).pcount≤6*c.length+6 := by
  have ⟨l,b,p⟩ := tally_flags c
  refine ⟨⟨loopFree_putW ..,l,trivial,trivial⟩,?_,?_⟩
  · have a := coinFree_putW (2 : Fin 4) (List.replicate (c.length/2+1) true)
    simp only [row,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨a,b,trivial,trivial⟩
  · simp [row,pcount,p]; omega

theorem rows_flags (c : List Bool) (n : ℕ) : (rows c n).LoopFree ∧ (rows c n).CoinFree ∧
    (rows c n).pcount ≤ n*(6*c.length+6)+1 := by
  induction n with
  | zero => exact ⟨trivial,rfl,by simp [rows,pcount,nop]⟩
  | succ n ih =>
    obtain ⟨l,b,p⟩ := row_flags c
    exact ⟨⟨l,ih.1⟩,by simpa [rows,CoinFree,coinFreeB] using And.intro b ih.2.1,
      by rw [Nat.succ_mul]; simp only [rows,pcount]; omega⟩

theorem flags (n m : ℕ) (cs : List (List Bool)) (h : ∀ c∈cs,c.length=m) :
    (guesses n cs).LoopFree ∧ (guesses n cs).CoinFree ∧ (guesses n cs).pcount≤cs.length*(n*(6*m+6)+2)+1 := by
  induction cs with
  | nil => exact ⟨trivial,rfl,by simp [guesses,nop,pcount]⟩
  | cons c cs ih =>
    obtain ⟨l,b,p⟩ := rows_flags c n
    obtain ⟨l',b',p'⟩ := ih (fun x hx => h x (by simp [hx]))
    rw [h c (by simp)] at p
    exact ⟨⟨trivial,l,l'⟩,by simpa [guesses,CoinFree,coinFreeB] using And.intro b b',
      by simp only [List.length_cons,guesses,pcount]; rw [Nat.succ_mul]; omega⟩

def ballots (P : List Bool → Bool) (n k : ℕ) (rs : List (List Bool)) :=
  (listSingles n).map (fun x => (nonzeroSelectors k).map (fun u => P (x.zipWith Bool.xor (listXorSelected n u rs))))

theorem law (P : List Bool → Bool) {n k : ℕ} (masks : Fin k → BitString n) :
    let rs := List.ofFn (fun j => List.ofFn (masks j))
    (machine n k).run ((ballots P n k rs).flatten) =
      PMF.pure (((candidateList (fun x => P (List.ofFn x)) masks).map List.ofFn).flatten) := by
  intro rs
  let cs := corrections k
  let vs := ballots P n k rs
  have hl : vs.length=n := by simp [vs,ballots,listSingles_eq_ofFn]
  have hv (v) (h : v∈vs) : v.length=(nonzeroSelectors k).length := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; simp
  have hc (c) (h : c∈cs) : c.length=(nonzeroSelectors k).length := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; simp
  have hw := flags n _ cs hc
  have bound : vs.flatten.length≤n*(nonzeroSelectors k).length := by
    have eq : vs.flatten.length=vs.length*(nonzeroSelectors k).length := by
      simp [vs,ballots,List.length_flatten,List.map_map,Function.comp_def]
    rw [eq,hl]
  rw [machine,run_toMachine _ (ElGamalM.wf_of_lf _ hw.1) _ _ _ _ bound,law_eq_run_of_coinFree _ hw.2.1,PMF.pure_map]
  have hh := guesses_run cs vs (fun c h v h' => (hv v h').trans (hc c h).symm) (inputStore 3 vs.flatten) (by simp [inputStore])
  rw [hl] at hh
  rw [hh]
  rw [← wordCandidates_eq_map P masks]
  simp [cs,corrections,vs,ballots,inputStore,wordCandidates,wordCandidate,corrected,nonzeroSelectors,rs,
    List.flatMap_map,Function.comp_def,List.map_map]
  rfl

def budget (n k : ℕ) :=
  let m := (nonzeroSelectors k).length
  NextBitForward.adapterBudget 4 (n*m) (2^k*(n*(6*m+6)+2)+1)

theorem cost (n k : ℕ) : (machine n k).cost ≤ budget n k := by
  have h := flags n (nonzeroSelectors k).length (corrections k) (by
    intro c hc; obtain ⟨g,_,rfl⟩ := List.mem_map.mp hc; simp)
  apply NextBitForward.adapter_cost _ h.1
  simpa [corrections,enumList] using h.2.2

end Foundations.SubsetSumBallots
