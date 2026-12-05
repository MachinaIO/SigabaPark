import Definitions.Def_Foundations_ROMKDFCacheReply
/-! # The complete tape machine for a bounded lazy ROM call -/
namespace Foundations.ROMKDF.HashHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM GGM ROM
open CacheEncoding CacheWrite CacheReply

theorem run_body (h : ROM.Params) (N L : ℕ) (q v : Word) (s : State)
    (hq : q.length≤L+1) (hv : v.length=h.outLen) (ok : BoundedHost.Good h N L s) :
    run (body h N L) (Function.update (ld [10,1] [q,enc N s]) 38 v) 41 = result h N q v s := by
  let B := room h N L
  let c := cache s
  let l := log s
  let rem := unary (N-s.publicLog.length)
  let ds := Front.dataS q v c l rem
  let pre := Function.update ds (3 : Fin 42) (q.drop h.maxInput)
  let z := scanEff pre (entries s)
  have hl := size h N L s ok
  have hB : (enc N s).length < B := by dsimp [B,room]; omega
  have fronted : run (Front.front (room h N L)) (Function.update (ld [10,1] [q,enc N s]) 38 v) = ds :=
    NMAC.FreshTable.run_front B q v c l rem hB
  rw [CacheReply.body,run_seq,fronted,run_seq,run_prim,run_seq,run_dropL]
  have hp : Function.update (Prim.apply (.copy (3 : Fin 42) 10) ds) 3
      (((Prim.copy (3 : Fin 42) 10).apply ds 3).drop h.maxInput) = pre := by
    simp [Prim.apply,pre,ds,Front.dataS,NMAC.FreshTable.dataS]
  change run (scanL (entryCap h) N ⨾ after B) _ 41 = _
  rw [hp,run_seq,run_scanL _ N (entries s) pre
    (by simpa [entries] using ok.2.2.1.trans ok.1) rfl rfl rfl rfl rfl rfl rfl (good_entries _ _ _ _ ok)]
  change run (after B) z 41 = _
  have keep (i : Fin 42) (hi : i.val < 12 ∨ 23 < i.val) : z i = pre i := by
    apply scanEff_other <;> intro e <;> subst i <;> omega
  have h25 : z 25=rem := keep 25 (by decide)
  have h3 : z 3=q.drop h.maxInput := (keep 3 (by decide)).trans (Function.update_self ..)
  have blank (i : Fin 42) (hi : i=5 ∨ i=7 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=41) :
      z i = [] := by
    rcases hi with e|e|e|e|e|e|e <;> subst i <;> exact keep _ (by decide)
  have ready : Ready z q c l rem :=
    ⟨keep 10 (by decide),keep 11 (by decide),keep 24 (by decide),h25,
      blank 5 (by decide),blank 7 (by decide),blank 31 (by decide),
      blank 32 (by decide),blank 33 (by decide),blank 41 (by decide)⟩
  have chooseEmit (f : Bool) (r : Fin 42) (y : Word) (e : z r=y) (hy : y.length≤h.outLen) :=
    run_emit h N L f r z q c l rem y ready e hq hy hl
  unfold after result
  rw [run_ifBlank,h25]
  by_cases active : s.publicLog.length<N
  · rw [if_neg (by simp [rem,unary]; omega),if_pos active,choose,run_ifBlank,h3]
    by_cases valid : q.length≤h.maxInput
    · rw [if_pos (List.drop_eq_nil_of_le valid),if_pos valid,run_ifBlank]
      have seen := scanEff_lookup (entries s) pre (by rfl)
      change (z 18,z 19,z 20) = (match lookV (entries s) q with
        | some a => ([true],[a.1],a.2) | none => ([],[],[])) at seen
      rw [query] at seen
      cases hit : s.table.lookup q with
      | none =>
        rw [hit] at seen
        simp only [Option.map_none,Prod.mk.injEq] at seen
        rw [if_pos seen.1,chooseEmit true 38 v (keep 38 (by decide)) hv.le,encoding_fresh]
        rfl
      | some y =>
        rw [hit] at seen
        simp only [Option.map_some,Prod.mk.injEq] at seen
        obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
        have hy := (ok.2.2.2 (q,y) (eq ▸ List.mem_append_right _ (List.mem_cons_self ..))).2
        rw [if_neg (by rw [seen.1];decide),chooseEmit false 20 y seen.2.2 hy.le,encoding_record]
        rfl
    · rw [if_neg (fun e => valid (List.drop_eq_nil_iff.mp e)),if_neg valid,
        chooseEmit false 30 [] (blank 30 (by decide)) (Nat.zero_le _),encoding_record]
      rfl
  · rw [if_pos (by simp [rem,unary,Nat.sub_eq_zero_of_le (by omega : N≤s.publicLog.length)]),if_neg active]
    have h40 : z 40=enc N s := keep 40 (by decide)
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl)
      · simp [blank 30 (by decide)]
      · exact h40 ▸ hB.le)]
    simp [blank 41 (by decide),blank 30 (by decide),h40]

theorem lf_body (h : ROM.Params) (N L : ℕ) : (body h N L).LoopFree :=
  ⟨⟨trivial,lf_rdL ..,trivial⟩,trivial,lf_dropL ..,lf_scanL ..,
    ⟨lf_frmL ..,⟨⟨⟨trivial,lf_set ..,lf_finish ..⟩,⟨trivial,lf_set ..,lf_finish ..⟩⟩,
      ⟨trivial,lf_set ..,lf_finish ..⟩⟩⟩⟩

theorem cf_body (h : ROM.Params) (N L : ℕ) : (body h N L).CoinFree := by
  let B := room h N L
  have ec (f : Bool) (r : Fin 42) : (emit B f r).CoinFree :=
    EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_set ..) (cf_finish ..))
  have a := ec true 38; have b := ec false 20; have c := ec false 30
  have d := cf_frmL (41 : Fin 42) B [30,40]
  have e := cf_scanL (entryCap h) N
  have f := cf_dropL (3 : Fin 42) h.maxInput
  have g := cf_rdL (1 : Fin 42) 8 B [11,24,25]
  change (Front.front B ⨾ _ ⨾ _ ⨾ _ ⨾ after B).CoinFree
  simp only [Front.front,NMAC.FreshTable.front,after,choose,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨⟨trivial,g,trivial⟩,trivial,f,e,d,⟨a,b⟩,c⟩

noncomputable def machine (h : ROM.Params) (N L : ℕ) :=
  let B := room h N L
  parseCM [10,1] h.outLen (body h N L) B B

theorem law (h : ROM.Params) (N L : ℕ) (q : Word) (s : State)
    (hq : q.length≤L+1) (ok : BoundedHost.Good h N L s) :
    (machine h N L).run (encodeTuple [q,enc N s]) =
      (BoundedHost.hash h N q s).map (fun z => encodeTuple [z.1,enc N z.2]) := by
  have hs := size h N L s ok
  rw [machine,run_parseCM _ (by unfold Reserved; decide) _ _ (lf_body ..) (cf_body ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl) <;> unfold room <;> omega)
    (by rw [PRFMAC.length_two]; unfold room; omega),← law_result]
  apply Probability.PMF.map_congr_on_support
  intro v hv
  exact run_body h N L q v s hq (BitString.length_of_mem_support_uniformList hv) ok

def bound (h : ROM.Params) (N L : ℕ) :=
  let B := room h N L
  KM*(B+2*(8*B+2)+3*h.outLen+300*(B+1)+h.maxInput+N*(32*entryCap h+25)+83)^2

theorem cost (h : ROM.Params) (N L : ℕ) : (machine h N L).cost ≤ bound h N L := by
  let B := room h N L
  have ce (f : Bool) (r : Fin 42) : pcount (emit B f r) ≤ 71*(B+1) := by
    have hs := count_set B f; have hf := count_finish B
    simp [emit,pcount]; omega
  have hb : pcount (body h N L) ≤ 300*(B+1)+h.maxInput+N*(32*entryCap h+25)+80 := by
    have h1 := ce true 38; have h2 := ce false 20; have h3 := ce false 30
    change pcount (Front.front B ⨾ _ ⨾ _ ⨾ _ ⨾ after B) ≤ _
    simp only [Front.front,NMAC.FreshTable.front,pcount,after,choose,pcount_rdL,pcount_dropL,
      pcount_scanL,pcount_frmL,List.length_cons,List.length_nil]; omega
  apply (cost_parseCM_le _ _ (lf_body ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  change B+2*(8*B+2)+3*h.outLen+pcount (body h N L)+3 ≤ _
  omega

end Foundations.ROMKDF.HashHandler
