import Definitions.Def_Foundations_DistinctECBDispatch

namespace Foundations.DistinctECBHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine GlueP GGMHM
open ElGamalM EtMM EtMR CTRR DistinctECBDispatch DistinctECBTraversal
open DistinctECB.Game PRFOutputBlocks
open DistinctECBPairGate (selected)

def params (n L : ℕ) : Cipher.Params := ⟨0,0,{L*n+1}⟩
def lengths (n L : ℕ) : Fin 42 → ℕ := fun _ => cap n L+2
def initial (s : Store (nT Mc0)) := ∃ q d,s=G Mc0 q (lv [] (mark d))
def last : Prog 42 := .prim (.copy 1 34) ⨾ .ifBlank 30 (putW 2 [true]) (.prim (.clear 2)) ⨾ keepP [1,2]
theorem last_flags : last.LoopFree ∧ last.CoinFree :=
  ⟨⟨trivial,⟨loopFree_putW ..,trivial⟩,lf_keepP ..⟩,cf_seq2 rfl (cf_seq2 (cf_ifBlank' (coinFree_putW ..) rfl) (cf_keepP ..))⟩
theorem last_run (msg rem c pad : W) : last.run (CBCR.VR msg rem c pad)=lv pad (if msg=[] then [true] else []) := by
  funext i
  simp only [last,run_seq,run_prim,Prim.apply,run_ifBlank,run_putW,run_keepP,lv,CBCR.VR_apply]
  split_ifs <;> simp_all [Function.update_apply,run_keepP,CBCR.VR_apply]

noncomputable def machine (n L : ℕ) (b : Bool) :=
  let p := params n L
  ((takePhase (Op := Fin 1) (cap n L) (eT Mc0)).seq (liftOps (ops' := 1) (viewPhase Mc0 (init n L b)))).seq
    ((repM (stepM p n) mN L).seq (liftOps (ops' := 1) (viewPhase Mc0 last)))
noncomputable def clock (n L : ℕ) (b : Bool) :=
  let p := params n L
  (takeTime (cap n L)+(init n L b).timeBoundT (lengths n L))+
    ((L*stepTime p n+tN p n n)+last.timeBoundT (ℓg p n n))
noncomputable def program (n L : ℕ) (b : Bool) (s : Store (nT Mc0)) :=
  let p := params n L
  ((pure (Function.update s (eT Mc0 tOut) ((s (eT Mc0 tIn)).take (cap n L+1)))) >>= vF (init n L b)) >>= fun t =>
    repF (stepF p n) (vF (Prog.nop (2:Fin 42))) L t >>= vF last

private theorem stable_all (p : Cipher.Params) (n : ℕ) : ∀ (k : ℕ) {s a : Store (nT Mc0)}, CBCR.PR p n s →
    Supp (repF (stepF p n) (vF (Prog.nop (2:Fin 42))) k s) a → CBCR.PR p n a
  | 0,_,_,hs,ha => CBCR.tNop p n hs ha
  | k+1,_,_,hs,ha => by
    obtain ⟨v,h₁,h₂⟩ := MRoutine.supp_bind ha
    obtain ⟨u,h₃,h₄⟩ := MRoutine.supp_bind h₁
    exact stable_all p n k (DistinctECBTraversal.stable p n (CBCR.supp_round p n hs h₃) h₄) h₂

private theorem points_size {n t : ℕ} (e : Fin t ↪ BitString n) :
    (points e).flatten.length=t*n := by
  rw [CBC.length_flatten_of n _ (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;exact PRF.funWord_length _)]
  simp [points]

theorem phases (n L : ℕ) (hn : 0<n) (b : Bool) : SRuns (machine n L b) (clock n L b) initial (program n L b) := by
  let p := params n L
  have t := (srunsTake (Op := Fin 1) (cap n L) (eT Mc0)).mono le_rfl (P' := initial)
    (by rintro s ⟨q,d,rfl⟩;rw [eT_out,eT_2];simp [lv])
  have i := ((srunsView Mc0 (init n L b) (wf_of_lf _ (flags n L b).1) (lengths n L)).lift (ops' := 1)).mono le_rfl
    (P' := fun s => ∃ q d,s=G Mc0 q (start n L q d)) (by
      rintro s ⟨q,d,rfl⟩;rw [G_comp];intro j;cases d <;> simp [start,lv,mark,lengths,Function.update_apply] <;> split_ifs <;> simp_all <;> omega)
  have front := t.seq i (fun s hs a ha => by
    obtain ⟨q,d,rfl⟩ := hs;rw [supp_pure ha,eT_out,eT_in,G_zero,update_G];exact ⟨q,d,rfl⟩)
  have fin := ((srunsView Mc0 last (wf_of_lf _ last_flags.1) (ℓg p n n)).lift (ops' := 1)).mono le_rfl
    (P' := CBCR.PR p n) (by rintro s ⟨q,m,r,c,a,inv,rfl⟩;rw [G_comp];exact CBCR.fits_VR p n inv)
  apply front.seq ((rounds p n L).seq fin (fun _ hs _ ha => stable_all p n L hs ha))
  intro s hs a ha
  obtain ⟨q,d,rfl⟩ := hs
  obtain ⟨u,h₁,h₂⟩ := MRoutine.supp_bind ha
  rw [supp_pure h₁,eT_out,eT_in,G_zero,update_G] at h₂
  change Supp (vF (init n L b) (G Mc0 q (start n L q d))) a at h₂
  rw [supp_view _ (flags n L b).2 h₂,init_run n L hn]
  cases d with
  | true => exact ⟨q,_,_,_,_,⟨by simp [p,params,maxL],by simp,⟨0,by simp⟩,by simp⟩,rfl⟩
  | false =>
    unfold selected
    cases e : parse n L q with
    | none => exact ⟨q,_,_,_,_,⟨by simp,by simp,⟨0,by simp⟩,by simp⟩,rfl⟩
    | some z =>
      let x := (points (select z b)).flatten
      have len : x.length=z.count*n := points_size ..
      have bound := Nat.mul_le_mul_right n (parse_bound _ _ _ _ e)
      refine ⟨q,true::x,x,[],[],⟨?_,by simp,⟨z.count,len⟩,by simp;omega⟩,rfl⟩
      simp [p,params,maxL,len,bound]

noncomputable def answer (n L : ℕ) (b : Bool) (f : W → W) (q : W) (d : Bool) : W × Bool :=
  if d then ([],true) else match parse n L q with
  | none => ([],false)
  | some z => (((points (select z b)).map f).flatten,true)

theorem law (n L : ℕ) (hn : 0<n) (b d : Bool) (f : W → W) (hf : ∀ x : W,x.length=n → (f x).length=n) (q : W) :
    ProbOracleComp.runWith (PRF.evalOracle n (fun x => PMF.pure (f x))) (program n L b (G Mc0 q (lv [] (mark d)))) () =
      PMF.pure (G Mc0 q (lv (answer n L b f q d).1 (mark (answer n L b f q d).2)),()) := by
  let p := params n L
  rw [program,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  dsimp only
  rw [eT_out,eT_in,G_zero,update_G,runWith_vF _ _ (flags n L b).2]
  change (PMF.pure (G Mc0 q ((init n L b).run (start n L q d)),())).bind _=_
  rw [init_run _ _ hn,PMF.pure_bind];dsimp only
  rw [ProbOracleComp.runWith_bind]
  have walk (m : W) (xs : List W) (hl : xs.length≤L) (hw : ∀ x∈xs,x.length=n) :=
    DistinctECBTraversal.law p n hn f hf q m L xs [] hl hw
  have empty (m : W) := walk m [] (by simp) (by simp)
  simp only [p,List.flatten_nil,List.map_nil,List.append_nil] at empty
  cases d with
  | true =>
    rw [show entry true _=CBCR.VR [true] [] [] [] from rfl,empty [true],PMF.pure_bind]
    simp [runWith_vF _ _ last_flags.2,last_run,answer,mark]
  | false =>
    unfold selected answer
    cases e : parse n L q with
    | none =>
      rw [show entry false (Option.map _ none)=CBCR.VR [] [] [] [] from rfl,empty [],PMF.pure_bind]
      simp [runWith_vF _ _ last_flags.2,last_run,mark]
    | some z =>
      let xs := points (select z b)
      have bound : xs.length≤L := by simpa [xs,points] using parse_bound n L q z e
      change (ProbOracleComp.runWith _ (repF _ _ L (G Mc0 q (CBCR.VR (true::xs.flatten) xs.flatten [] []))) ()).bind _=_
      rw [walk _ xs bound (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;exact PRF.funWord_length _),PMF.pure_bind]
      simp [runWith_vF _ _ last_flags.2,last_run,mark,xs]

end Foundations.DistinctECBHandler
