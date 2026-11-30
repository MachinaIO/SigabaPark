import Definitions.Def_Foundations_NMAC_FreshWrite

/-! # A tape machine for one fresh-oracle call of the NMAC simulation -/
namespace Foundations.NMAC.FreshTable
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM Foundations.GGM

def front (B : ℕ) : Prog 42 := .prim (.copy 40 1) ⨾ rdL 1 8 B [11,24,25] ⨾ .prim (.copy 12 11)

def dataS (q v c ks rem : List Bool) : Store 42 := fun i =>
  if i=10 then q else if i=38 then v else if i=11 ∨ i=12 then c else if i=24 then ks else
  if i=25 then rem else if i=40 then encodeTuple [c,ks,rem] else []

theorem run_front (B : ℕ) (q v c ks rem : List Bool) (hs : (encodeTuple [c,ks,rem]).length < B) :
    run (front B) (Function.update (ld [10,1] [q,encodeTuple [c,ks,rem]]) 38 v) = dataS q v c ks rem := by
  rw [PRFMAC.length_three] at hs
  rw [front,run_seq,run_prim,run_seq,run_rdL (by decide) B [11,24,25] [c,ks,rem] [] _ rfl
    (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro w (rfl|rfl|rfl) <;> omega)
    (by simp [ld,updApp,Prim.apply]) (by simp [ld,updApp,Prim.apply]),run_prim]
  funext i
  simp [dataS,ld,updApp,Prim.apply,Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

def after (B : ℕ) : Prog 42 :=
  .ifBlank 25 (frmL 41 B [30,40]) (.ifBlank 9 (.ifBlank 18 (writeP B) (frmL 41 B [20,40]))
    (frmL 41 B [30,40]))

def body (p : PrefixFreePRF.Params) (N B : ℕ) : Prog 42 :=
  front B ⨾ .prim (.copy 3 10) ⨾ QueryCheck.checkP p.blockLen p.maxBlocks ⨾
  scanL (entryBound p) N ⨾ after B

private theorem final_pair (B : ℕ) (r : Fin 42) (hr : r ≠ 41) (hr' : r ≠ 40) (s : Store 42)
    (ho : s 41 = []) (h1 : (s r).length ≤ B) (h2 : (s 40).length ≤ B) :
    run (frmL 41 B [r,40]) s 41 = encodeTuple [s r,s 40] := by
  rw [run_frmL _ _ _ _ (by simp [hr']) (by simp [Ne.symm hr]) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro i (rfl|rfl) <;> assumption)]
  simp [ho]

theorem run_body (p : PrefixFreePRF.Params) (N L : ℕ) (q v : List Bool) (st : VTab)
    (hq : q.length ≤ L+1) (hv : v.length = p.outLen) (hs : Cap.Good p N st) :
    let B := room p N L
    run (body p N B) (Function.update (ld [10,1] [q,enc N st]) 38 v) 41 =
      decode p q st N v := by
  let B := room p N L
  let c := cache st
  let ks := PairMachine.table st
  let rem := unary (N-st.length)
  let s := dataS q v c ks rem
  have hz := enc_length p N st hs
  have hlen := hz
  rw [enc,PRFMAC.length_three] at hlen
  have hB : (enc N st).length < B := by dsimp [B,room]; omega
  change run (body p N B) (Function.update (ld [10,1] [q,encodeTuple [c,ks,rem]]) 38 v) 41 = _
  rw [body,run_seq,run_front B q v c ks rem hB,run_seq,run_prim]
  have sc : Prim.apply (.copy 3 10) s = QueryCheck.view s (some q) := by
    funext i
    by_cases h : i=9 <;> simp [Prim.apply,QueryCheck.view,s,dataS,Function.update_apply,h]
  rw [sc,run_seq,QueryCheck.run_checkP]
  let z := QueryCheck.view s (if QueryCheck.accept p q then some [] else none)
  have zoth (i : Fin 42) (h3 : i≠3) (h9 : i≠9) : z i = s i := by
    dsimp [z]; split <;> simp [QueryCheck.view,Function.update_apply,h3,h9]
  have z9 : z 9 = if QueryCheck.accept p q then [] else [true] := by
    dsimp [z]; split <;> simp [QueryCheck.view]
  change run (scanL (entryBound p) N ⨾ after B) z 41 = _
  rw [run_seq,run_scanL _ N (tags st) z (by simpa [tags] using hs.1)
    (by rw [zoth 12 (by decide) (by decide)]; rfl)
    (by rw [zoth 8 (by decide) (by decide)]; rfl)
    (by rw [zoth 13 (by decide) (by decide)]; rfl)
    (by rw [zoth 14 (by decide) (by decide)]; rfl)
    (by rw [zoth 15 (by decide) (by decide)]; rfl)
    (by rw [zoth 16 (by decide) (by decide)]; rfl)
    (by rw [zoth 17 (by decide) (by decide)]; rfl) (tagOk p N st hs)]
  let u := scanEff z (tags st)
  have keep (i : Fin 42) (ha : i.val < 12 ∨ 23 < i.val ∨ (13 ≤ i.val ∧ i.val ≤ 17)) :
      u i = z i := by apply scanEff_other <;> intro h <;> subst h <;> omega
  have reg (i : Fin 42) (ha : i.val < 12 ∨ 23 < i.val ∨ (13 ≤ i.val ∧ i.val ≤ 17))
      (h3 : i ≠ 3) (h9 : i ≠ 9) : u i = s i := (keep i ha).trans (zoth i h3 h9)
  have h41 : u 41 = [] := reg 41 (by decide) (by decide) (by decide)
  have h40 : u 40 = enc N st := reg 40 (by decide) (by decide) (by decide)
  have h30 : u 30 = [] := reg 30 (by decide) (by decide) (by decide)
  have h25 : u 25 = rem := reg 25 (by decide) (by decide) (by decide)
  have h10 : u 10 = q := reg 10 (by decide) (by decide) (by decide)
  have h11 : u 11 = c := reg 11 (by decide) (by decide) (by decide)
  have h24 : u 24 = ks := reg 24 (by decide) (by decide) (by decide)
  have h38 : u 38 = v := reg 38 (by decide) (by decide) (by decide)
  have h9 := (keep 9 (by decide)).trans z9
  have fail : run (frmL 41 B [30,40]) u 41 = encodeTuple [[],enc N st] := by
    rw [final_pair _ _ (by decide) (by decide) _ h41 (by simp [h30]) (by rw [h40];exact hB.le),h30,h40]
  change run (after B) u 41 = _
  unfold after decode
  by_cases hc : st.length < N
  · have hrem : u 25 ≠ [] := by simp [h25,rem,unary];omega
    rw [run_ifBlank,if_neg hrem,run_ifBlank]
    by_cases ha : QueryCheck.accept p q
    · rw [h9,if_pos ha,if_pos rfl,if_pos ⟨hc,ha⟩,run_ifBlank]
      have hl := scanEff_lookup (tags st) z (by rw [zoth 18 (by decide) (by decide)];rfl)
      change (u 18,u 19,u 20) = _ at hl
      have z10 : z 10 = q := zoth 10 (by decide) (by decide)
      have z19 : z 19 = [] := zoth 19 (by decide) (by decide)
      have z20 : z 20 = [] := zoth 20 (by decide) (by decide)
      rw [z10,z19,z20] at hl
      cases he : lookV (tags st) q with
      | some a =>
        rw [he] at hl; simp only [Prod.mk.injEq] at hl
        rw [if_neg (by rw [hl.1];decide)]
        have hin := lookV_mem he
        obtain ⟨e,hem,ee⟩ := List.mem_map.mp hin
        have hy : a.2.length = p.outLen := by
          have ev := congrArg (fun x : List Bool × (Bool × List Bool) => x.2.2) ee
          exact ev ▸ (hs.2 e hem).2
        rw [final_pair _ _ (by decide) (by decide) _ h41 (by rw [hl.2.2,hy]; dsimp [B,room];omega)
          (by rw [h40];exact hB.le),hl.2.2,h40]
      | none =>
        rw [he] at hl; simp only [Prod.mk.injEq] at hl
        rw [if_pos hl.1,run_writeP B u (reg 28 (by decide) (by decide) (by decide))
          (reg 29 (by decide) (by decide) (by decide)) (reg 39 (by decide) (by decide) (by decide)) h41]
        · simp only [h10,h38,h11,h24,h25,newState,c,ks,rem,unary,List.tail_replicate]
        all_goals
          simp only [h10,h38,h11,h24,h25,newState,c,ks,rem,encE,PRFMAC.length_three,List.length_append,
            length_frame,List.length_singleton,List.length_tail,unary,List.length_replicate,B,room]
          simp only [unary,List.length_replicate] at hlen
          omega
    · have ha' := Bool.eq_false_iff.mpr ha
      simp [ha',h9,fail]
  · have hrem : u 25 = [] := by simp [h25,rem,unary,Nat.sub_eq_zero_of_le (by omega : N ≤ st.length)]
    rw [run_ifBlank,if_pos hrem,fail,if_neg (by simp [hc])]


theorem body_lf (p : PrefixFreePRF.Params) (N B : ℕ) : (body p N B).LoopFree :=
  ⟨⟨trivial,lf_rdL ..,trivial⟩,trivial,QueryCheck.check_lf ..,lf_scanL ..,
    ⟨lf_frmL ..,⟨⟨write_lf ..,lf_frmL ..⟩,lf_frmL ..⟩⟩⟩

theorem body_cf (p : PrefixFreePRF.Params) (N B : ℕ) : (body p N B).CoinFree := by
  have hrd := cf_rdL (1 : Fin 42) 8 B [11,24,25]
  have hch := QueryCheck.check_cf p.blockLen p.maxBlocks
  have hsc := cf_scanL (entryBound p) N
  have hno := cf_frmL (41 : Fin 42) B [30,40]
  have hyes := cf_frmL (41 : Fin 42) B [20,40]
  have hnew := write_cf B
  simp only [body,front,after,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨⟨trivial,hrd,trivial⟩,trivial,hch,hsc,hno,⟨hnew,hyes⟩,hno⟩

theorem body_count (p : PrefixFreePRF.Params) (N B : ℕ) : pcount (body p N B) =
    104*B + p.maxBlocks*(10*p.blockLen+11) + N*(32*entryBound p+25)+60 := by
  simp [body,front,after,pcount,pcount_rdL,QueryCheck.check_count,pcount_scanL,pcount_frmL,write_count]
  ring

noncomputable def handler (p : PrefixFreePRF.Params) (N L : ℕ) : Machine :=
  let B := room p N L
  parseCM [10,1] p.outLen (body p N B) B B

theorem run_handler (p : PrefixFreePRF.Params) (N L : ℕ) (q : List Bool) (st : VTab)
    (hq : q.length ≤ L+1) (hs : Cap.Good p N st) :
    (handler p N L).run (encodeTuple [q,enc N st]) =
      (Cap.oracle p N (0,q) st).map (fun r => encodeTuple [r.1,enc N r.2]) := by
  have hl := enc_length p N st hs
  rw [handler,run_parseCM _ (by unfold Reserved;decide) _ _ (body_lf ..) (body_cf ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl) <;> unfold room <;> omega)
    (by rw [PRFMAC.length_two]; unfold room;omega),← decode_law]
  rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  exact congrArg PMF.pure (run_body p N L q v st hq (BitString.length_of_mem_support_uniformList hv) hs)

theorem cost_handler (p : PrefixFreePRF.Params) (N L : ℕ) :
    let B := room p N L
    (handler p N L).cost ≤ KM*(B+3*p.outLen+1+2*(8*B+2)+1+
      (104*B+p.maxBlocks*(10*p.blockLen+11)+N*(32*entryBound p+25)+60)+1)^2 := by
  apply (cost_parseCM_le _ _ (body_lf ..) _ _).trans
  simp only [List.length_cons,List.length_nil,body_count]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

end Foundations.NMAC.FreshTable
