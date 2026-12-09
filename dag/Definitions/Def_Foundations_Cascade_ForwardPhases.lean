import Definitions.Def_Foundations_NMAC_ForwardTail

/-! # Calling the host between two executions of the closed cascade handler

The first execution emits a framed request and its continuation. After the host
answers, the routine packs the bounded answer with the continuation, restores
the original query layout, and runs the same closed machine to finish the call.
The two executions share the machine's work tapes.
-/
namespace Foundations.Cascade.ForwardPhases
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine GlueP ElGamalM NMAC.Forward Yao.HandlerLocal
abbrev Word := List Bool

def packP (B : ℕ) : Prog 42 :=
  GGMHM.frmL 31 B [1,2] ⨾ .prim (.copy 2 31) ⨾ .prim (.clear 31)

theorem pack_lf (B : ℕ) : (packP B).LoopFree := ⟨GGMHM.lf_frmL ..,trivial,trivial⟩
theorem pack_cf (B : ℕ) : (packP B).CoinFree := cf_seq2 (GGMHM.cf_frmL ..) rfl

theorem run_pack (B : ℕ) (a mid : Word) (ha : a.length ≤ B) (hm : mid.length ≤ B) :
    run (packP B) (lv a mid) = lv [] (encodeTuple [a,mid]) := by
  rw [packP,run_seq,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro j (rfl|rfl) <;> simp [lv,ha,hm]),
    run_seq,run_prim,run_prim]
  funext j
  by_cases h : j=1 <;> by_cases h' : j=2 <;> by_cases h'' : j=31 <;>
    simp [Prim.apply,Function.update_apply,lv,clrL,h,h',h'']

def packed (R E : ℕ) := 2*R+2*E+2
def packTime (B : ℕ) := timeBoundT (packP B) (fun _ => B)
noncomputable def packPhase (M : Machine) (B : ℕ) :=
  liftOps (ops' := 1) (viewPhase M (packP B))

theorem runs_pack (M : Machine) (B : ℕ) :
    SRuns (packPhase M B) (packTime B)
      (fun s => ∃ q a m, a.length ≤ B ∧ m.length ≤ B ∧ s=G M q (lv a m))
      (fun s => pure (Inline.layout (m := 42+mTapes M) (s 0) []
        (encodeTuple [s (eW M 1),s (eW M 2)]))) := by
  rintro _ ⟨q,a,m,ha,hm,rfl⟩
  have hv : Fits (lv a m) (fun _ => B) := by
    intro i;simp only [lv];split_ifs <;> simp_all
  have h := ((srunsView M (packP B) (wf_of_lf _ (pack_lf B)) (fun _ => B)).lift (ops' := 1))
    (G M q (lv a m)) (by simpa only [G_comp] using hv)
  dsimp only at h
  rw [G_comp,denote_eq_run_of_coinFree _ (pack_cf B),map_pure,embedF_G,ProbOracleComp.sample_pure,
    run_pack B a m ha hm] at h
  simpa only [packPhase,packTime,G_zero,G_eW,lv,ite_true,show (2 : Fin 42) ≠ 1 by decide,ite_false,layout_G] using h

/-- Reading a framed pair from the output of a closed machine. -/
theorem program_pair (M : Machine) (L E : ℕ) (q es : Word) (hq : q.length≤L)
    (D : PMF (Word × Word))
    (h : M.run (encodeTuple [q,es]) = D.map (fun v => encodeTuple [v.1,v.2])) :
    ProbComp.eval (program M L E q es) = D.map (fun z => G M q (lv z.1 z.2)) := by
  have ht : q.take (L+1) = q := List.take_of_length_le (by omega)
  simp only [program,ProbComp.eval_map,ht]
  change (M.run (encodeTuple [q,es])).map _ = _
  rw [h,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have hmem : encodeTuple [z.1,z.2] ∈ (M.run (encodeTuple [q,es])).support := by
    rw [h];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  have hlen := MLoop.length_le_time_of_mem_run _ _ _ hmem
  rw [GGMRoutine.len_pair] at hlen
  simp only [Function.comp_apply]
  rw [GGMRoutine.run_stC _ _ _ _ _ (by unfold NN;omega) (by unfold NN;omega)]

noncomputable def phases2 (M : Machine) (T E H R : ℕ) :=
  ((liftOps (ops' := 1) (phases T E M)).seq (tailPhase M)).seq
    ((packPhase M (R+E)).seq (liftOps (ops' := 1) (phases T (packed R E) M)))

noncomputable def clock (M : Machine) (T E H R : ℕ) :=
  (tT T E M+tailTime H R E)+(packTime (R+E)+tT T (packed R E) M)

noncomputable def routine (M : Machine) (T E H R : ℕ) :=
  fwdF (phases2 M T E H R) (clock M T E H R)

noncomputable def second (M : Machine) (T E R : ℕ) (s : Store (nT M)) :=
  ProbOracleComp.sample (spec := fun _ : Fin 1 × Word => Word)
    (program M T (packed R E) (s 0) (s (eW M 2)))

noncomputable def packStore (M : Machine) (s : Store (nT M)) : Store (nT M) :=
  Inline.layout (s 0) [] (encodeTuple [s (eW M 1),s (eW M 2)])

noncomputable def call (M : Machine) (T E R : ℕ) (q es : Word) :=
  (ProbOracleComp.sample (program M T E q es) >>= tailLaw M R) >>=
    (fun st => pure (packStore M st) >>= second M T E R)

theorem runs (M : Machine) (T E H R : ℕ) (q es : Word) (hq : q.length≤T) (he : es.length≤E)
    (prep : PMF (Word × Word))
    (hpre : M.run (encodeTuple [q,es]) = prep.map (fun z => encodeTuple [NMAC.ComparePhase.request z.1 R,z.2]))
    (hb : ∀ z∈prep.support,z.1.length≤H ∧ z.2.length≤E) :
    SRuns (phases2 M T E H R) (clock M T E H R)
      (fun s => s = Inline.layout q [] es) (fun _ => call M T E R q es) := by
  let pp := prep.map (fun v => (NMAC.ComparePhase.request v.1 R,v.2))
  have hp : M.run (encodeTuple [q,es]) = pp.map (fun v => encodeTuple [v.1,v.2]) := by
    simpa [pp,PMF.map_comp,Function.comp_def] using hpre
  have hd := program_pair M T E q es hq pp hp
  rw [show pp = _ from rfl,PMF.map_comp] at hd
  have h12 := (opened M T E q es he).seq (runs_tail M H R E) (by
    intro s hs w hh
    have hw := supp_sample hh
    rw [hd] at hw
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact ⟨q,z.1,z.2,(hb z hz).1,(hb z hz).2,rfl⟩)
  let P := fun st : Store (nT M) => ∃ a m : Word, a.length≤R ∧ m.length≤E ∧ st=G M q (lv a m)
  have h3 := (runs_pack M (R+E)).mono le_rfl (P' := P) (by
    rintro _ ⟨a,m,ha,hm,rfl⟩; exact ⟨q,a,m,by omega,by omega,rfl⟩)
  have h4 : SRuns (liftOps (ops' := 1) (phases T (packed R E) M)) (tT T (packed R E) M)
      (fun st => ∃ es' : Word, es'.length≤packed R E ∧ st=Inline.layout q [] es') (second M T E R) := by
    rintro _ ⟨es',hes',rfl⟩
    exact opened M T (packed R E) q es' hes' _ rfl
  have h34 := h3.seq h4 (by
    rintro _ ⟨a,m,ha,hm,rfl⟩ w hh
    rw [supp_pure hh]
    exact ⟨encodeTuple [a,m],by rw [PRFMAC.length_two];unfold packed;omega,by simp [G_zero,G_eW,lv]⟩)
  apply h12.seq h34
  intro s hs w hh
  obtain ⟨v,hv,hw⟩ := MRoutine.supp_bind hh
  have hv' := supp_sample hv
  rw [hd] at hv'
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv'
  obtain ⟨a,_,rfl⟩ := supp_map hw
  exact ⟨a.take R,z.2,List.length_take_le ..,(hb z hz).2,by simp [G_zero,G_eW,lv]⟩

end Foundations.Cascade.ForwardPhases
