import Definitions.Def_Foundations_HMAC_RedFamily

/-! The first nest hybrid samples a block, compresses it with the IV, and
concatenates the result after the chaining key fetched from the top oracle. -/
namespace Foundations.HMAC.RedOuter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM Foundations.Cascade.Tape

def callP (w : List Bool) (L : ℕ) : Prog 42 :=
  NumberKit.emitW 4 w ⨾ frmN 4 38 L ⨾ frmL 41 L [4,0]

theorem lf_call (w : List Bool) (L : ℕ) : (callP w L).LoopFree :=
  ⟨DHM.lf_emitW ..,lf_frmN ..,lf_frmL ..⟩

theorem cf_call (w : List Bool) (L : ℕ) : (callP w L).CoinFree :=
  EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (cf_frmN ..) (cf_frmL ..))

def words (pw iv k v : List Bool) := encodeTuple [encodeTuple [pw,iv,k],v]

noncomputable def start (w : List Bool) (n L : ℕ) : Machine :=
  pM (coinsL 38 37 n ⨾ callP w L) L

theorem start_run (pw iv v : List Bool) (n L : ℕ) (h : 10*(pw.length+iv.length+v.length+n+1) ≤ L) :
    (start (encodeTuple [pw,iv]) n L).run v = (uniformWord n).map (fun k => words pw iv k v) := by
  rw [start,run_pM_law _ (show (_ ⨾ _).LoopFree from ⟨lf_coinsL ..,lf_call ..⟩) _ _ (by omega),
    law_seq,law_coinsL (by decide) _ _ (by simp [inputStore]),PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hl := BitString.length_of_mem_support_uniformList hk
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree _ (cf_call ..),PMF.pure_map]
  simp only [callP,run_seq,NumberKit.run_emitW]
  rw [run_frmN (a := 38) (by decide) _ _ (by simp [inputStore,Function.update_apply];omega),
    run_frmL 41 L [4,0] _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false];rintro i (rfl|rfl) <;>
        simp [inputStore,Function.update_apply,PRFMAC.length_two,length_frame] <;> omega)]
  simp [words,encodeTuple_cons,encodeTuple_nil,inputStore,Function.update_apply,List.append_assoc]

theorem start_cost (w : List Bool) (n L : ℕ) :
    (start w n L).cost ≤ KM*(20*L+3*n+w.length+20)^2 := by
  apply (cost_pM_le _ (show (_ ⨾ _).LoopFree from ⟨lf_coinsL ..,lf_call ..⟩) _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [callP,pcount,pcount_coinsL,pcount_frmN,pcount_frmL,DHM.pcount_emitW];omega

def joinP (L : ℕ) : Prog 42 := .prim (.copy 41 2) ⨾ rdN 41 1 39 (L+1)
noncomputable def joinM (L : ℕ) := parseM [1,2] (joinP L) (L+1) L

theorem join_run (y v : List Bool) (L : ℕ) (h : 8*(y.length+v.length+1) ≤ L) :
    (joinM L).run (encodeTuple [MultiTapeTM.frame y,v]) = PMF.pure (v++y) := by
  rw [joinM,run_parseM _ (by unfold Reserved;decide) _ (show (joinP L).LoopFree from ⟨trivial,lf_rdN ..⟩)
    (EtMR.cf_seq2 (by rfl) (cf_rdN ..)) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro i (rfl|rfl) <;> (try rw [length_frame]) <;> omega)
    (by rw [PRFMAC.length_two,length_frame];omega),joinP,run_seq,run_prim,
    run_rdN (by decide) (by decide) (by decide) y [] _ _ (by change _ = _ ++ []; simp; rfl) rfl (by omega)]
  rfl

theorem join_cost (L : ℕ) : (joinM L).cost ≤ KM*(30*L+40)^2 := by
  apply (cost_parseM_le _ (show (joinP L).LoopFree from ⟨trivial,lf_rdN ..⟩) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [joinP,pcount,pcount_rdN];omega

def cap (s : Setting) (b : ℕ) := 50*((baseW b s.chainLen s.blockLen).length+s.iv.length+s.chainLen+s.blockLen+1)

noncomputable def compression (s : Setting) (hb : Impl PRF.sig) :=
  if s.chainLen=0 then wordMP (MultiTapeTM.frame []) else hb.machine PRF.Alg.eval

theorem compression_run (s : Setting) (b : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig)
    (hiv : s.iv.length=s.chainLen) (hB : IsBot s b hf hb) (hw : PRF.WellFormed (botParams s b) hb)
    (k : List Bool) (hk : k.length=s.blockLen) :
    (compression s hb).run (encodeTuple [baseW b s.chainLen s.blockLen,s.iv,k]) =
      PMF.pure (MultiTapeTM.frame (hf s.iv k)) := by
  unfold compression
  split
  · rename_i hz
    have hl := hlen_of_bot s b hf hb hB hw _ _ hiv hk
    rw [hz,List.length_eq_zero_iff] at hl
    rw [hl,run_wordMP]
  · refine (PMF.map_id _).symm.trans (Glue.map_eq_pure_of_support _ id _ ?_)
    exact raw_prf b _ _ hb hf hB hw (by omega) _ _ hiv hk

noncomputable def core (s : Setting) (b : ℕ) (hb : Impl PRF.sig) (M : Machine) :=
  let L := cap s b
  let w := baseW b s.chainLen s.blockLen
  (start (encodeTuple [w,s.iv]) s.blockLen L).andThenLin
    ((Carry.onFirst (compression s hb) L).andThenLin ((joinM L).andThenLin M))

noncomputable def top1 (s : Setting) (b : ℕ) (hb : Impl PRF.sig) (M : Machine) :=
  RedPrefixes.fetch s (core s b hb M)

theorem top1_law (s : Setting) (b t : ℕ) (pw : List Bool) (A : Machine 1)
    (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig)
    (hiv : s.iv.length=s.chainLen) (hB : IsBot s b hf hb) (hw : PRF.WellFormed (botParams s b) hb)
    (M : Machine) (hm : ∀ k : List Bool, k.length=RedStep.wordLen s → M.run k = keyGame s pw hf A k) :
    TopRed1 s t pw hf A (top1 s b hb M) := by
  intro φ hv
  let w := baseW b s.chainLen s.blockLen
  let v := φ s.iv
  let L := cap s b
  rw [top1,RedPrefixes.fetch_law s hiv _ φ hv,core,Machine.run_andThenLin,
    start_run _ _ _ _ _ (by unfold cap;omega),PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hlen := BitString.length_of_mem_support_uniformList hk
  have hy := hlen_of_bot s b hf hb hB hw _ _ hiv hlen
  dsimp only [Function.comp_apply]
  rw [Machine.run_andThenLin,words,encodeTuple_cons,Carry.run_onFirst _ _ _ _
    (by simp [cap,List.length_append,length_frame,PRFMAC.length_three,encodeTuple_single];omega),
    compression_run s b hf hb hiv hB hw k hlen,PMF.pure_map,PMF.pure_bind,← encodeTuple_cons,
    Machine.run_andThenLin,join_run _ _ _ (by unfold cap;omega),PMF.pure_bind,hm _ (by
      rw [List.length_append,hy,hv];rfl)]

end Foundations.HMAC.RedOuter
