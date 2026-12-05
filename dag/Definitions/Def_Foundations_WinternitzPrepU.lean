import Definitions.Def_Foundations_WinternitzRead
import Definitions.Def_Foundations_WinternitzJobs
import Definitions.Def_Foundations_WinternitzR_Pre

/-! # Preparing the Winternitz simulation from a challenge and independent coins -/
namespace Foundations.WinternitzPrepU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR Foundations.WinternitzRead Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def Q (p : Params) := p.chains*p.iters
def T (p : Params) := p.chains*(p.iters+1)
def B (p : Params) := 20*((sigPw p).length+T p*(2*p.len+2*p.iters+4)+Q p+p.len+1)

def sel (p : Params) (j : ℕ) := (List.range (T p)).map fun q =>
  let i := q/(p.iters+1)
  if i=chainOf p j then none else some i

theorem sel_len (p : Params) (j : ℕ) : (sel p j).length=T p := by simp [sel]
theorem sel_valid (p : Params) (j : ℕ) : ∀ ix∈sel p j,valid p.chains ix := by
  intro ix h;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have hi : q/(p.iters+1)<p.chains := Nat.div_lt_of_lt_mul (by simpa [T,Nat.mul_comm] using List.mem_range.mp hq)
  dsimp
  split
  · simp [valid]
  · intro i h;cases h;exact hi

theorem sel_source (p : Params) (xs : List (List Bool)) (y : List Bool) (j : ℕ) (hl : xs.length=p.chains) :
    (sel p j).map (source xs y) = bases p (baseW p xs y j) := by
  simp only [sel,bases,List.map_map,T]
  apply List.map_congr_left
  intro q hq
  have hi : q/(p.iters+1)<xs.length := by rw [hl];apply Nat.div_lt_of_lt_mul;simpa [Nat.mul_comm] using List.mem_range.mp hq
  change source xs y (if _ then none else some _) = _
  split_ifs with h
  · rw [h,getD_baseW_self p xs y j (h ▸ hi)];rfl
  · rw [getD_baseW_ne p xs y j h];rfl

theorem counts_len (p : Params) : (countsWord (counts p)).length≤T p*(2*p.iters+1) := by
  apply (Glue.length_encodeTuple_le _ p.iters ?_).trans (by simp [length_counts,T])
  intro u h;obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hc
  simpa [unary] using Nat.le_of_lt_succ (Nat.mod_lt q (Nat.succ_pos p.iters))

def branch (p : Params) (j : ℕ) : Prog 42 :=
  gather p.len (sel p j) ⨾ putW 1 (countsWord (counts p)) ⨾ putW 4 (unary j) ⨾ frmL 41 (B p) [1,8,4]

theorem branch_run (p : Params) (j : ℕ) (xs : List (List Bool)) (y : List Bool) (s : Store 42)
    (hl : xs.length=p.chains) (hw : ∀ z∈xs,z.length=p.len) (hy : y.length=p.len) (hj : j≤Q p)
    (h2 : s 2=encodeTuple xs) (h13 : s 13=y) (h12 : s 12=[]) (h8 : s 8=[]) (ho : s 41=[]) :
    run (branch p j) s 41=encodeTuple [countsWord (counts p),encodeTuple (bases p (baseW p xs y j)),unary j] := by
  let bs := bases p (baseW p xs y j)
  have hbw : ∀ z∈bs,z.length=p.len := (good_tp p j hj _ (words_baseW p xs y j hw hy)
    ((length_baseW p xs y j).trans hl)).words
  have hb : (encodeTuple bs).length=T p*(2*p.len+1) := by rw [Glue.length_encodeTuple_eq _ _ hbw,length_bases,T]
  have hc := counts_len p
  rw [branch,run_seq,gather_run p.len _ xs y s (hl ▸ sel_valid p j) hw hy.le h2 h13 h12,
    h8,List.nil_append,sel_source p xs y j hl,run_seq,run_putW,run_seq,run_putW]
  change run (frmL 41 (B p) _) (Function.update (Function.update (Function.update s 8 (encodeTuple bs)) 1 _) 4 _) 41=_
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [B,hb,unary,Nat.mul_add] at * <;> omega)]
  simp [bs,ho]

theorem lf_branch (p : Params) (j : ℕ) : (branch p j).LoopFree :=
  ⟨lf_gather ..,loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩
theorem cf_branch (p : Params) (j : ℕ) : (branch p j).CoinFree := by
  have a := cf_gather p.len (sel p j)
  have b := coinFree_putW (1 : Fin 42) (countsWord (counts p))
  have c := coinFree_putW (4 : Fin 42) (unary j)
  have d := cf_frmL 41 (B p) [1,8,4]
  simpa [branch,CoinFree,coinFreeB] using And.intro a (And.intro b (And.intro c d))

def finishSample (p : Params) : Prog 42 :=
  .prim (.copy 2 41) ⨾ .prim (.copy 13 0) ⨾ .prim (.clear 41) ⨾ dispatch 31 (branch p) 0 (Q p)
theorem lf_finish (p : Params) : (finishSample p).LoopFree := ⟨trivial,trivial,trivial,lf_dispatch _ _ (lf_branch p) ..⟩
theorem cf_finish (p : Params) : (finishSample p).CoinFree := by
  simpa [finishSample,CoinFree,coinFreeB] using cf_dispatch 31 _ (cf_branch p) 0 (Q p)

def sampleP (p : Params) (t : ℕ) : Prog 42 :=
  LamportResidueU.sample (Q p) t ⨾ LamportKeysU.keys p.len p.chains ⨾ finishSample p
theorem lf (p : Params) (t : ℕ) : (sampleP p t).LoopFree :=
  ⟨⟨lf_coinsL ..,loopFree_putW ..,LamportResidueU.lf_scan ..⟩,LamportKeysU.lf ..,lf_finish ..⟩

noncomputable def sampleM (p : Params) (t : ℕ) := pM (sampleP p t) p.len

theorem sample_run (p : Params) (t : ℕ) (y : List Bool) (hQ : 0<Q p) (hy : y.length=p.len) :
    (sampleM p t).run y = (NumberKit.expSampler (Q p) t).bind fun j =>
      (Lamport.uniformWords p.len p.chains).map fun xs =>
        encodeTuple [countsWord (counts p),encodeTuple (bases p (baseW p xs y j)),unary j] := by
  rw [sampleM,run_pM_law _ (lf ..) _ _ hy.le,sampleP,law_seq,
    LamportResidueU.law_sample _ _ _ hQ (by rfl) (by rfl) (by rfl),PMF.map_bind,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler hQ hj
  simp only [Function.comp_apply,law_seq]
  rw [LamportKeysU.law_keys _ _ _ (by rfl) (by rfl),PMF.map_bind,PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := Lamport.mem_support_uniformWords hxs
  simp only [Function.comp_apply,law_eq_run_of_coinFree _ (cf_finish p),PMF.pure_map]
  apply congrArg PMF.pure
  rw [finishSample,run_seq,run_prim,run_seq,run_prim,run_seq,run_prim,dispatch_run _ _ _ _ j _ hj'.le (by rfl),Nat.zero_add]
  apply branch_run p j xs y _ hl hw hy hj'.le <;> rfl

def sampleCost (p : Params) (t : ℕ) :=
  let q := Q p
  let b := T p*readCost p.len p.chains+1+(T p*(2*p.iters+1)+1)+(q+1)+(3*(5*B p+2)+1)
  KM*(p.len+((3*t+1)+(q+1)+(t*(q*(q+6)+4)+1)+(p.chains*(8*p.len+3)+1)+
    (3+(q+1)*(b+2)))+1)^2

theorem sample_cost (p : Params) (t : ℕ) (hq : 0<Q p) : (sampleM p t).cost ≤ sampleCost p t := by
  let q := Q p
  let b := T p*readCost p.len p.chains+1+(T p*(2*p.iters+1)+1)+(q+1)+(3*(5*B p+2)+1)
  have hb : ∀ j,0≤j → j≤0+q → pcount (branch p j)≤b := by
    intro j _ hj
    have h := gather_count p.len p.chains (sel p j) (sel_valid p j)
    have hc := counts_len p
    rw [sel_len] at h
    simp only [b,branch,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil,length_unary]
    omega
  have h := count_dispatch 31 (branch p) 0 q b hb
  have hscan := LamportResidueU.scan_count q 0 t hq
  apply (cost_pM_le _ (lf p t) _).trans
  unfold sampleCost
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp only [sampleP,LamportResidueU.sample,finishSample,pcount,pcount_coinsL,pcount_putW,
    LamportResidueU.digits,List.length_replicate,LamportKeysU.count]
  change _ ≤ p.len + ((3*t+1)+(q+1)+(t*(q*(q+6)+4)+1)+(p.chains*(8*p.len+3)+1)+(3+(q+1)*(b+2)))+1
  dsimp only [q] at *;omega

def pkSel (p : Params) (j : ℕ) := (List.range p.chains).map fun i =>
  some (i*(p.iters+1)+(if i=chainOf p j then p.iters-levelOf p j else p.iters))

theorem pkSel_valid (p : Params) (j : ℕ) : ∀ ix∈pkSel p j,valid (T p) ix := by
  intro ix hx;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  intro l hl;cases hl
  apply idx_lt p (List.mem_range.mp hi);split <;> omega

theorem pkSel_source (p : Params) (tbl : List (List Bool)) (j : ℕ) :
    (pkSel p j).map (source tbl []) = pkT p j tbl := by
  simp only [pkSel,pkT,List.map_map]
  apply List.map_congr_left
  intro i _;by_cases h : i=chainOf p j <;> simp [Function.comp_apply,source,h]

def emit (p : Params) (j : ℕ) : Prog 42 := gather p.len (pkSel p j) ⨾ putW 1 (sigPw p) ⨾
  frmL 3 (B p) [1,8] ⨾ putW 4 (unary j) ⨾ putW 5 [false] ⨾ frmL 41 (B p) [3,4,2,5]

theorem lf_emit (p : Params) (j : ℕ) : (emit p j).LoopFree :=
  ⟨lf_gather ..,loopFree_putW ..,lf_frmL ..,loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩
theorem cf_emit (p : Params) (j : ℕ) : (emit p j).CoinFree := by
  have a := cf_gather p.len (pkSel p j)
  have b := coinFree_putW (1 : Fin 42) (sigPw p)
  have c := cf_frmL 3 (B p) [1,8]
  have d := coinFree_putW (4 : Fin 42) (unary j)
  have e := coinFree_putW (5 : Fin 42) [false]
  have f := cf_frmL 41 (B p) [3,4,2,5]
  simpa [emit,CoinFree,coinFreeB] using And.intro a (And.intro b (And.intro c (And.intro d (And.intro e f))))

def finalP (p : Params) := dispatch 31 (emit p) 0 (Q p)
noncomputable def finalM (p : Params) := parseM [31,2] (finalP p) (B p+1) (B p)
theorem final_run (p : Params) (j : ℕ) (tbl : List (List Bool)) (hj : j≤Q p) (ht : tbl.length=T p)
    (hw : ∀ z∈tbl,z.length=p.len) :
    (finalM p).run (encodeTuple [unary j,encodeTuple tbl])=
      PMF.pure (LamportR.encSt (advInput p (pkT p j tbl),j,tbl,false)) := by
  let ws := [unary j,encodeTuple tbl]
  let s := Function.update (ld ([31,2] : List (Fin 42)) ws) 31 []
  let pk := encodeTuple (pkT p j tbl)
  have lt : (encodeTuple tbl).length=T p*(2*p.len+1) := by rw [Glue.length_encodeTuple_eq _ _ hw,ht]
  have hpk : ∀ z∈pkT p j tbl,z.length=p.len := by
    intro z hz;rw [← pkSel_source] at hz
    obtain ⟨ix,hi,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,him,rfl⟩ := List.mem_map.mp hi
    have hv := pkSel_valid p j _ hi
    have hlt := hv _ rfl
    rw [← ht] at hlt
    rw [source,List.getD_eq_getElem _ _ hlt]
    exact hw _ (List.getElem_mem _)
  have hp : pk.length=p.chains*(2*p.len+1) := by
    dsimp [pk];rw [Glue.length_encodeTuple_eq _ _ hpk];simp [pkT]
  have hle : p.chains*(2*p.len+1)≤T p*(2*p.len+1) := by
    apply Nat.mul_le_mul_right;exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hh : (encodeTuple ws).length≤B p := by
    simp [ws,PRFMAC.length_two,length_unary,lt,B,Nat.mul_add];omega
  change (finalM p).run (encodeTuple ws)=_
  rw [finalM,finalP,run_parseM [31,2] (by unfold Reserved;decide) _ (lf_dispatch 31 _ (lf_emit p) 0 (Q p))
    (cf_dispatch 31 _ (cf_emit p) 0 (Q p)) _ _ ws rfl (fun z hz =>
      Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hh)) hh,
    dispatch_run _ _ _ _ j _ hj (by rfl),Nat.zero_add]
  change PMF.pure (run (emit p j) s 41)=_
  rw [emit,run_seq,gather_run p.len _ tbl [] s (ht ▸ pkSel_valid p j) hw (by simp) (by rfl) (by rfl) (by rfl),
    pkSel_source,run_seq,run_putW]
  let s₁ := Function.update (Function.update s 8 pk) 1 (sigPw p)
  change PMF.pure (run (frmL 3 (B p) [1,8] ⨾ _) s₁ 41)=_
  have h₁ : run (frmL 3 (B p) [1,8]) s₁=Function.update (clrL s₁ [1,8]) 3 (advInput p (pkT p j tbl)) := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> simp [s₁,hp,B,Nat.mul_add] at * <;> omega)]
    simp [s₁,s,ws,ld,updApp,advInput,pk,sigPw]
  rw [run_seq,h₁,run_seq,run_putW,run_seq,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;>
      simp [s₁,s,ws,ld,updApp,clrL,advInput,PRFMAC.length_two,length_unary,← show sigPw p=Signature.paramsWord (sigParams p) from rfl,← show
        pk=encodeTuple (pkT p j tbl) from rfl,hp,lt,B,Nat.mul_add] at * <;> omega)]
  simp [s₁,s,ws,ld,updApp,clrL,LamportR.encSt,unary]

noncomputable def machine (p : Params) (k t : ℕ) (G : Machine) :=
  (sampleM p t).andThenLin ((WinternitzJobs.evaluate p k (Q p) (T p) G).andThenLin (finalM p))

theorem machine_run (p : Params) (k t : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len)
    (y : List Bool) (hy : y.length=p.len) (hq : 0<Q p) :
    (machine p k t (g.machine IterOneWay.Alg.eval)).run y =
      (NumberKit.expSampler (Q p) t).bind fun j =>
        (Lamport.uniformWords p.len p.chains).map fun xs => LamportR.encSt (stOf p f xs y j) := by
  rw [machine,Machine.run_andThenLin,sample_run p t y hq hy,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler hq hj
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hx
  obtain ⟨hl,hw⟩ := Lamport.mem_support_uniformWords hx
  let zs := baseW p xs y j
  have hz : zs.length=p.chains := (length_baseW p xs y j).trans hl
  have hzw := words_baseW p xs y j hw hy
  have ok := good_tp p j hj'.le zs hzw hz
  simp only [Function.comp_apply,Machine.run_andThenLin]
  rw [WinternitzJobs.evaluate_lists p k (Q p) (T p) g f hf hfl hn (unary j) (counts p) (bases p zs)
    (by simpa [unary] using hj'.le) (length_counts p) (length_bases p zs) ok.csLe ok.words,PMF.pure_bind]
  change (finalM p).run (encodeTuple [unary j,encodeTuple (tableOf p f zs)])=_
  rw [final_run p j _ hj'.le (length_tableOf ..) (words_tableOf p f hfl zs hzw hz)]
  simp [stOf,zs,pkT_eq p f xs hl y j]

def emitCost (p : Params) := p.chains*readCost p.len (T p)+1+((sigPw p).length+1)+
  (2*(5*B p+2)+1)+(Q p+1)+2+(4*(5*B p+2)+1)
def finalCost (p : Params) := KM*(B p+2*(8*(B p+1)+2)+(Q p+1)*(emitCost p+2)+2)^2

theorem final_cost (p : Params) : (finalM p).cost ≤ finalCost p := by
  have h : ∀ j,0≤j → j≤0+Q p → pcount (emit p j) ≤ emitCost p := by
    intro j _ hj
    have hg := gather_count p.len (T p) _ (pkSel_valid p j)
    have hl : (pkSel p j).length=p.chains := by simp [pkSel]
    rw [hl] at hg
    simp only [emit,emitCost,pcount,pcount_putW,pcount_frmL,List.length_nil,List.length_cons,length_unary]
    omega
  have hd := count_dispatch 31 (emit p) 0 (Q p) (emitCost p) h
  apply (cost_parseM_le _ (lf_dispatch _ _ (lf_emit p) 0 (Q p)) _ _).trans
  unfold finalCost
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simpa only [List.length_cons,List.length_nil] using Nat.add_le_add_right (Nat.add_le_add_left hd _) 2

def factor (p : Params) (k t : ℕ) := 500000*sampleCost p t*
  (500000*WinternitzJobs.factor (owPw p k) p.len p.iters (Q p) (T p)*finalCost p)
theorem cost (p : Params) (k t : ℕ) (G : Machine) (hq : 0<Q p) :
    (machine p k t G).cost ≤ factor p k t * G.cost^36 := by
  have h := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000
    (WinternitzJobs.evaluate_cost p k (Q p) (T p) G)) (final_cost p))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (sample_cost p t hq)) h).trans (le_of_eq ?_)
  unfold factor;ring

end Foundations.WinternitzPrepU
