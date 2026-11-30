import Definitions.Def_Foundations_Cascade_NodeDispatch

/-! # Selecting the planted cascade node on tape

The lookup scan counts distinct stored nodes in insertion order. Its count
and the remaining unary position select the kind of a newly visited node.
A sampled key is ignored unless the new node lies after the planted position.
-/
namespace Foundations.Cascade.SelectCell
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP GGM GGMHM LazyChildren LazySim CacheLookup RedLookup NodeDispatch

def newP : Prog 42 :=
  .prim (.eq 21 3 30) ⨾ .ifBit 30 (.prim (.snoc 19 false))
    (.ifBlank 23 (.prim (.snoc 19 false) ⨾ .prim (.copy 20 38) ⨾ .prim (.cons 20 true))
      (.prim (.snoc 19 true)))

def prog (B t L : ℕ) : Prog 42 :=
  .prim (.copy 23 3) ⨾ scanL B t ⨾ .ifBlank 18 newP (Prog.nop 18) ⨾ frmL 41 L [19,20]

def bytes (v : Cell) := encodeTuple [[(payload v).1],(payload v).2]

def withCoin (ts : Nodes) (key : List Word) (pos : ℕ) (r : Word) :=
  match lookN ts key with
  | some v => v
  | none => if ts.length=pos then plantedCell else if ts.length<pos then randomCell else keyedCell r

theorem draw_eq (p : PRF.Params) (ts : Nodes) (key : List Word) (pos : ℕ) :
    (uniformWord p.keyLen).map (withCoin ts key pos) = chooseCell (fresh p pos) key 0 ts := by
  change (uniformWord p.keyLen).map (fun r => withCoin ts key pos r) = _
  cases hh : lookN ts key with
  | some v => simp [withCoin,chooseCell,hh]; exact PMF.map_const _ _
  | none =>
    by_cases he : ts.length=pos
    · simp [withCoin,chooseCell,fresh,hh,he]; exact PMF.map_const _ _
    by_cases hl : ts.length<pos <;> simp [withCoin,chooseCell,fresh,hh,he,hl] <;> exact PMF.map_const _ _

private theorem finish (s : Store 42) (B : ℕ) (v : Cell) (h19 : s 19=[(payload v).1])
    (h20 : s 20=(payload v).2) (h41 : s 41=[]) (hl : (payload v).2.length≤B) (hb : 1≤B) :
    run (frmL 41 B [19,20]) s 41 = bytes v := by
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro i (rfl|rfl) <;> simp [h19,h20,hl,hb])]
  simp [bytes,h41,h19,h20]

theorem run_prog (B t L pos : ℕ) (ts : Nodes) (key : List Word) (r : Word) (s : Store 42)
    (hs : s=Function.update (ld [10,12,3] [encodeTuple key,tableWord (encoded ts),unary pos]) 38 r)
    (ht : ts.length≤t) (he : ∀ e∈encoded ts, EntOK B e)
    (hv : ∀ v,lookN ts key=some v → (payload v).2.length≤L)
    (hr : r.length+1≤L) :
    run (prog B t L) s 41 = bytes (withCoin ts key pos r) := by
  subst s
  let s0 := Function.update (ld [10,12,3] [encodeTuple key,tableWord (encoded ts),unary pos]) (38 : Fin 42) r
  let s1 := Prim.apply (.copy (23 : Fin 42) 3) s0
  let s2 := scanEff s1 (encoded ts)
  have hc : (encoded ts).length=ts.length := by simp [encoded,tagged,nodes]
  have hk : s1 10=encodeTuple key := rfl
  have hx : lookV (encoded ts) (s1 10) = (lookN ts key).map payload := by
    rw [hk,encoded,look_tagged,nodes,lookN_map]
  have hh := scanEff_lookup (encoded ts) s1 (by rfl)
  rw [hx] at hh
  have h3 : s2 3=unary pos := (scanEff_other _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans rfl
  have h38 : s2 38=r := (scanEff_other _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans rfl
  have h41 : s2 41=[] := (scanEff_other _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans rfl
  have h21 : s2 21=unary ts.length := by dsimp only [s2]; rw [scanEff_21,hc];rfl
  have h23 : s2 23=unary (pos-ts.length) := by
    dsimp only [s2]; rw [scanEff_23,hc]
    change (List.replicate pos true).drop ts.length = _
    simp [unary]
  change run (prog B t L) s0 41=_
  rw [prog,run_seq,run_prim,run_seq,run_scanL B t (encoded ts) s1 (hc.trans_le ht)
    rfl rfl rfl rfl rfl rfl rfl he,run_seq,run_ifBlank]
  change run (frmL 41 L [19,20]) (if s2 18=[] then run newP s2 else run (Prog.nop 18) s2) 41=_
  change (s2 18,s2 19,s2 20)=_ at hh
  cases H : lookN ts key with
  | some v =>
    rw [H] at hh
    change (s2 18,s2 19,s2 20)=([true],[(payload v).1],(payload v).2) at hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨hf,hv1,hv2⟩ := hh
    simp only [withCoin,H,hf,List.cons_ne_nil,ite_false,run_nop]
    exact finish s2 L v hv1 hv2 h41 (hv v H) (by omega)
  | none =>
    rw [H] at hh
    change (s2 18,s2 19,s2 20)=([],[],[]) at hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨hf,h19,h20⟩ := hh
    simp only [withCoin,H,hf,ite_true,newP,run_seq,run_prim,run_ifBit,Prim.apply,Function.update_self,hd_cons]
    by_cases h : ts.length=pos
    · rw [if_pos h,if_pos (by simp [h21,h3,h])]
      apply finish <;> (try simp [run_prim,Prim.apply,h19,h20,h41,plantedCell,payload]) <;> omega
    · have heq : unary ts.length ≠ unary pos := by
        intro e
        have := congrArg List.length e
        simp [unary] at this;exact h this
      rw [if_neg h,if_neg (by simp [h21,h3,heq]),run_ifBlank]
      by_cases hl : ts.length<pos
      · rw [if_pos hl,if_neg (by simp [h23,unary];omega)]
        apply finish <;> (try simp [run_prim,Prim.apply,h19,h20,h41,randomCell,payload,tableWord,children,encodeTuple_nil]) <;> omega
      · rw [if_neg hl,if_pos (by simp [h23,unary,Nat.sub_eq_zero_of_le (by omega : pos ≤ ts.length)])]
        apply finish <;> (try simp [run_seq,run_prim,Prim.apply,h19,h20,h41,h38,keyedCell,payload]) <;> omega

theorem lf_prog (B t L : ℕ) : (prog B t L).LoopFree :=
  ⟨trivial,lf_scanL ..,⟨⟨trivial,trivial,⟨trivial,trivial,trivial⟩,trivial⟩,trivial⟩,lf_frmL ..⟩

theorem cf_prog (B t L : ℕ) : (prog B t L).CoinFree := by
  have h := cf_scanL B t
  have h' := cf_frmL (41 : Fin 42) L [19,20]
  simp_all [prog,newP,Prog.nop,CoinFree,coinFreeB]

noncomputable def machine (k B t L N : ℕ) := parseCM [10,12,3] k (prog B t L) (N+1) N

theorem run_machine (p : PRF.Params) (B t L N pos : ℕ) (ts : Nodes) (key : List Word)
    (ht : ts.length≤t) (he : ∀ e∈encoded ts, EntOK B e)
    (hv : ∀ v,lookN ts key=some v → (payload v).2.length≤L) (hk : p.keyLen+1≤L)
    (hi : (encodeTuple [encodeTuple key,tableWord (encoded ts),unary pos]).length≤N) :
    (machine p.keyLen B t L N).run (encodeTuple [encodeTuple key,tableWord (encoded ts),unary pos]) =
      (chooseCell (fresh p pos) key 0 ts).map bytes := by
  have h := hi
  rw [PRFMAC.length_three] at h
  rw [machine,run_parseCM _ (by unfold Reserved;decide) _ _ (lf_prog ..) (cf_prog ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro v (rfl|rfl|rfl) <;> omega) hi,
    ← draw_eq,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro r hr
  exact run_prog B t L pos ts key r _ rfl ht he hv (by rwa [BitString.length_of_mem_support_uniformList hr])

theorem cost_machine (k B t L N : ℕ) : (machine k B t L N).cost ≤ KM *
    (N+3*(8*(N+1)+2)+3*k+ (t*(32*B+25)+2*(5*L+2)+15)+3)^2 := by
  apply (cost_parseCM_le _ k (lf_prog ..) _ _).trans
  simp [prog,newP,pcount,pcount_scanL,pcount_frmL,Prog.nop]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

end Foundations.Cascade.SelectCell
