import Definitions.Def_Foundations_Cascade_QueryGate

/-! # Splitting a validated query at the sampled cascade level

The input has known block width. Each consumed unary level bit moves exactly
one complete frame. The result identifies short queries and otherwise gives
the node, the raw oracle query, and the remaining cascade frames.
-/
namespace Foundations.Cascade.SplitQuery
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM
abbrev Word := List Bool

def move (n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 10
  | m+1 => .ifBlank 11 (Prog.nop 11) (.ifBlank 10 (Prog.nop 10)
      (mvL 12 10 (2*n+1) ⨾ .prim (.tail 11) ⨾ move n m))

def moveState (s : Store 42) (xs : List Word) (w : ℕ) :=
  Function.update (Function.update (Function.update s 10 (encodeTuple (xs.drop w)))
    12 (s 12 ++ encodeTuple (xs.take w))) 11 (unary (w-xs.length))

theorem run_move (n m w : ℕ) (xs : List Word) (s : Store 42) (hw : w≤m)
    (hq : s 10=encodeTuple xs) (hi : s 11=unary w) (hn : ∀ x∈xs,x.length=n) :
    run (move n m) s = moveState s xs w := by
  induction m generalizing w xs s with
  | zero =>
    obtain rfl : w=0 := by omega
    simp [move,moveState,encodeTuple_nil,← hq,← hi]
  | succ m ih =>
    cases w with
    | zero =>
      rw [move,run_ifBlank,if_pos (by simp [hi,unary]),run_nop]
      funext j
      by_cases a : j=10 <;> by_cases b : j=11 <;> by_cases c : j=12 <;>
        simp [moveState,Function.update_apply,a,b,c,hq,hi,unary,encodeTuple_nil]
    | succ w =>
      cases xs with
      | nil =>
        rw [move,run_ifBlank,if_neg (by simp [hi,unary,List.replicate_succ]),run_ifBlank,
          if_pos (by simp [hq,encodeTuple_nil]),run_nop]
        funext j
        by_cases a : j=10 <;> by_cases b : j=11 <;> by_cases c : j=12 <;>
          simp [moveState,Function.update_apply,a,b,c,hq,hi,unary,encodeTuple_nil]
      | cons x xs =>
        have hx := hn x (by simp)
        have hframe : (frame x).length=2*n+1 := by simp [Prog.length_frame,hx]
        have hq' : s 10=frame x++encodeTuple xs := hq
        rw [move,run_ifBlank,if_neg (by simp [hi,unary,List.replicate_succ]),run_ifBlank,
          if_neg (by simp [hq',frame]),run_seq,run_mvL (by decide),run_seq,run_prim]
        rw [← hframe,hq',List.take_left,List.drop_left]
        rw [ih w xs _ (by omega) (by simp [Prim.apply]) (by simp [Prim.apply,hi,unary,List.replicate_succ])
          (fun a ha => hn a (by simp [ha]))]
        funext j
        by_cases a : j=10 <;> by_cases b : j=11 <;> by_cases c : j=12 <;>
          simp [moveState,Prim.apply,Function.update_apply,a,b,c,encodeTuple_cons,List.append_assoc]

def out (w : ℕ) (xs : List Word) :=
  if xs.length ≤ w then encodeTuple [[],encodeTuple (xs.take w),[],[]]
  else encodeTuple [[true],encodeTuple (xs.take w),xs.getD w [],encodeTuple (xs.drop (w+1))]

def finish (n B : ℕ) : Prog 42 :=
  .ifBlank 10 (Prog.nop 10) (.prim (.snoc 13 true) ⨾ rdN 14 10 8 (n+1)) ⨾
    frmL 41 B [13,12,14,10]

def body (n ell B : ℕ) := move n ell ⨾ finish n B

private theorem drop_step {xs : List Word} {w : ℕ} (h : w<xs.length) :
    xs.drop w = xs.getD w [] :: xs.drop (w+1) := by
  rw [List.getD_eq_getElem _ _ h,List.drop_eq_getElem_cons h]

theorem run_body (n ell B w : ℕ) (xs : List Word) (s : Store 42)
    (hw : w≤ell) (hq : s 10=encodeTuple xs) (hi : s 11=unary w)
    (hn : ∀ x∈xs,x.length=n) (hp : s 12=[]) (hf : s 13=[]) (ha : s 14=[])
    (hd : s 8=[]) (ho : s 41=[]) (h1 : 1≤B) (h2 : n≤B)
    (hb : ∀ ys : List Word,ys.length ≤ xs.length → (∀ y∈ys,y.length=n) → (encodeTuple ys).length ≤ B) :
    run (body n ell B) s 41 = out w xs := by
  have hpre := hb (xs.take w) (by simp) (fun y hy => hn y (List.mem_of_mem_take hy))
  have hsuf := hb (xs.drop (w+1)) (by simp) (fun y hy => hn y (List.mem_of_mem_drop hy))
  rw [body,run_seq,run_move _ _ _ _ _ hw hq hi hn,finish,run_seq,run_ifBlank]
  by_cases h : xs.length≤w
  · have he := List.drop_eq_nil_of_le h
    rw [if_pos (by simp [moveState,he,encodeTuple_nil]),run_nop,run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro j (rfl|rfl|rfl|rfl) <;> simp [moveState,hf,hp,ha,he,encodeTuple_nil,hpre])]
    simp [moveState,hp,hf,ha,ho,out,h,he,encodeTuple_nil]
  · have hlt : w<xs.length := by omega
    have hx : (xs.getD w []).length=n := by rw [List.getD_eq_getElem _ _ hlt];exact hn _ (List.getElem_mem hlt)
    have he := drop_step hlt
    rw [if_neg (by simp [moveState,he,encodeTuple_cons,frame]),run_seq,run_prim,
      run_rdN (by decide) (by decide) (by decide) (xs.getD w []) (encodeTuple (xs.drop (w+1)))
        (n+1) _ (by simp [Prim.apply,moveState,he,encodeTuple_cons]) (by simp [Prim.apply,moveState,hd]) (by omega)]
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro j (rfl|rfl|rfl|rfl) <;> simp [Prim.apply,moveState,hp,hf,ha,hx,hpre,hsuf,h1,h2]
      exact hx.le.trans h2)]
    simp [Prim.apply,moveState,hp,hf,ha,ho,out,h]

theorem move_lf (n m : ℕ) : (move n m).LoopFree := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨trivial,trivial,lf_mvL ..,trivial,ih⟩

theorem move_cf (n m : ℕ) : (move n m).CoinFree := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := cf_mvL (12 : Fin 42) 10 (2*n+1)
    simp_all [move,Prog.nop,Prog.CoinFree,Prog.coinFreeB]

theorem body_lf (n ell B : ℕ) : (body n ell B).LoopFree :=
  ⟨move_lf ..,⟨trivial,trivial,lf_rdN ..⟩,lf_frmL ..⟩

theorem body_cf (n ell B : ℕ) : (body n ell B).CoinFree := by
  have h := move_cf n ell
  have h' := cf_rdN (14 : Fin 42) 10 8 (n+1)
  have h'' := cf_frmL (41 : Fin 42) B [13,12,14,10]
  simp_all [body,finish,Prog.nop,Prog.CoinFree,Prog.coinFreeB]

theorem count_move (n m : ℕ) : pcount (move n m) = m*(2*(2*n+1)+6)+1 := by
  induction m with
  | zero => simp [move,pcount,Prog.nop]
  | succ m ih => simp [move,pcount,Prog.nop,pcount_mvL,ih];ring

def cap (n ell : ℕ) := 2*(ell*(2*n+1))+2*ell+n+3
noncomputable def machine (n ell : ℕ) := parseM [10,11] (body n ell (cap n ell)) (cap n ell+1) (cap n ell)

theorem run_machine (n ell w : ℕ) (xs : List Word) (hw : w≤ell) (hl : xs.length≤ell)
    (hn : ∀ x∈xs,x.length=n) :
    (machine n ell).run (encodeTuple [encodeTuple xs,unary w]) = PMF.pure (out w xs) := by
  have bound (ys : List Word) (hy : ys.length≤xs.length) (hn' : ∀ y∈ys,y.length=n) :=
    (Glue.length_encodeTuple_le ys n (fun a ha => (hn' a ha).le)).trans (Nat.mul_le_mul_right _ (hy.trans hl))
  have ht := bound xs le_rfl hn
  have hi : (encodeTuple [encodeTuple xs,unary w]).length ≤ cap n ell := by
    rw [PRFMAC.length_two];simp only [unary,List.length_replicate,cap];omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (body_lf ..) (body_cf ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro a (rfl|rfl) <;> simp [unary,cap] <;> omega) hi,
    run_body _ _ _ _ xs _ hw rfl rfl hn rfl rfl rfl rfl rfl (by unfold cap;omega) (by unfold cap;omega)
      (fun ys hy hn' => (bound ys hy hn').trans (by unfold cap;omega))]

theorem cost_machine (n ell : ℕ) : (machine n ell).cost ≤ KM *
    (cap n ell+2*(8*(cap n ell+1)+2)+(ell*(2*(2*n+1)+6)+1+8*(n+1)+4*(5*cap n ell+2)+6)+2)^2 := by
  apply (cost_parseM_le _ (body_lf ..) _ _).trans
  simp [body,finish,pcount,Prog.nop,pcount_rdN,pcount_frmL,count_move]
  apply le_of_eq;ring

end Foundations.Cascade.SplitQuery
